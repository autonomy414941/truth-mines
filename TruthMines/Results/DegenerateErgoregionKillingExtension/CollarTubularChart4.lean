module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.HorizonNHEKDetermination4

/-!
# Degenerate Horizon Collar Tubular Diffeomorphism, `S¹`-Averaged Collar Function, and Bochner Axis Ray

Constructs the global geometric ingredients of `DegenerateCollarConvexityPackage4` on any
`S : RotatingDegenerateVacuumExterior4`:

1. **Diffeomorphism Pullback of Covariant Hessians (`covHessian4_pullback_on`)**: Coordinate
   invariance of `covHessian4`, `dirDeriv4`, `bilinForm4`, and `quadForm4` under smooth local
   spacetime diffeomorphisms.
2. **Global Collar Tubular Diffeomorphism (`exists_collar_tubular_diffeo`)**: Shows that
   `collarTubularMap3 S u = spatialProj4 (S.transverseJet4 (radialProj3 u) (euclidNorm3 u - 1))`
   restricts to a `C^∞` diffeomorphism from a spherical shell `tubShell3 r_tub` around
   `unitSphere3` onto an open horizon-collar neighborhood `W_tub ⊆ S.W_col`, mapping
   `{u ∈ tubShell3 r_tub | 1 < euclidNorm3 u}` onto `W_tub ∩ S.Q`.
3. **`S¹`-Averaged Stationary Collar Function (`σ_3`, `σ`)**: Averages the NHEK-adapted radial
   profile `(‖Ξ⁻¹(q)‖ - 1) / (1 + y_S(radialProj3(Ξ⁻¹(q)))²)` over `S.spatialFlow3` on an
   `S¹`-invariant sub-collar `W_inv ⊆ W_tub`, preserving the `R = 0` first radial jet
   `1 / (1 + y_S(w)²)` while guaranteeing exact `S¹`-invariance of `W_col'`, `C_plus`, `C_minus`,
   and `V_ann`.
4. **Bochner Symmetry-Axis Ray (`exists_axis_point_in_collar`) & Twist-Potential Component
   Reachability (`component_meets_collar_of_transverse`)**.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set Filter
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Diffeomorphism pullback invariance of covariant Hessians -/

lemma dirDeriv4_pullback {f : Vec4 → ℝ} {Φ : Vec4 → Vec4} {x : Vec4}
    (hf : DifferentiableAt ℝ f (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (u : Vec4) :
    dirDeriv4 (fun z => f (Φ z)) x u =
      dirDeriv4 f (Φ x) (fun k => ∑ a : Fin 4, jacobianMat4 Φ x k a * u a) := by
  unfold dirDeriv4
  simp_rw [pderiv4_comp_vec4 hf hΦ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma bilinForm4_pullbackSym2_4 (Φ : Vec4 → Vec4) (g : Sym2Field4) (x u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ g x) u v =
      bilinForm4 (g (Φ x))
        (fun k => ∑ a : Fin 4, jacobianMat4 Φ x k a * u a)
        (fun l => ∑ b : Fin 4, jacobianMat4 Φ x l b * v b) := by
  unfold bilinForm4
  simp_rw [pullbackSym2_4_apply]
  simp only [Fin.sum_univ_four]
  ring

lemma quadForm4_pullbackSym2_4 (Φ : Vec4 → Vec4) (g : Sym2Field4) (x u : Vec4) :
    quadForm4 (pullbackSym2_4 Φ g x) u =
      quadForm4 (g (Φ x)) (fun k => ∑ a : Fin 4, jacobianMat4 Φ x k a * u a) :=
  bilinForm4_pullbackSym2_4 Φ g x u u

lemma covHessian4_pullback_on {Φ : Vec4 → Vec4} {g : Sym2Field4} {f : Vec4 → ℝ}
    {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hf : ContDiffOn ℝ 2 f V)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (u v : Vec4) :
    covHessian4 (pullbackSym2_4 Φ g) (fun z => f (Φ z)) x u v =
      covHessian4 g f (Φ x)
        (fun k => ∑ a : Fin 4, jacobianMat4 Φ x k a * u a)
        (fun l => ∑ b : Fin 4, jacobianMat4 Φ x l b * v b) := by
  have hΦx2 : ContDiffAt ℝ 2 Φ x := hΦ.contDiffAt (hU.mem_nhds hx)
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (hΦx2.of_le one_le_two).differentiableAt one_ne_zero
  have hfx2 : ContDiffAt ℝ 2 f (Φ x) := hf.contDiffAt (hV.mem_nhds (hmaps hx))
  have hf_diff : DifferentiableAt ℝ f (Φ x) :=
    (hfx2.of_le one_le_two).differentiableAt one_ne_zero
  have hdf_diff : ∀ q : Fin 4, DifferentiableAt ℝ (pderiv4 q f) (Φ x) := fun q =>
    (contDiffAt_pderiv4 (n := 1) q hfx2 (by norm_num)).differentiableAt one_ne_zero
  have hJ_diff : ∀ q b : Fin 4, DifferentiableAt ℝ (fun z => jacobianMat4 Φ z q b) x := by
    intro q b
    have hcq : ContDiffAt ℝ 2 (fun z => Φ z q) x :=
      (coordCLM4 q).contDiff.contDiffAt.comp x hΦx2
    exact (contDiffAt_pderiv4 (n := 1) b hcq (by norm_num)).differentiableAt one_ne_zero
  have hdd_f : ∀ a b : Fin 4,
      pderiv4 a (pderiv4 b (fun z => f (Φ z))) x =
        ∑ q : Fin 4,
          ((∑ p : Fin 4, pderiv4 p (pderiv4 q f) (Φ x) * jacobianMat4 Φ x p a) *
              jacobianMat4 Φ x q b +
            pderiv4 q f (Φ x) * pderiv4 a (pderiv4 b (fun z => Φ z q)) x) := by
    intro a b
    have hev : pderiv4 b (fun z => f (Φ z)) =ᶠ[nhds x]
        fun y => ∑ q : Fin 4, pderiv4 q f (Φ y) * jacobianMat4 Φ y q b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hΦy : DifferentiableAt ℝ Φ y :=
        ((hΦ.contDiffAt (hU.mem_nhds hy)).of_le one_le_two).differentiableAt one_ne_zero
      have hfy : DifferentiableAt ℝ f (Φ y) :=
        ((hf.contDiffAt (hV.mem_nhds (hmaps hy))).of_le one_le_two).differentiableAt one_ne_zero
      exact pderiv4_comp_vec4 hfy hΦy b
    rw [pderiv4_eq_of_eventuallyEq hev a]
    have hfq_diff : ∀ q : Fin 4, DifferentiableAt ℝ (fun y => pderiv4 q f (Φ y)) x :=
      fun q => (hdf_diff q).comp x hΦ_diff
    have hterm_diff : ∀ q : Fin 4, q ∈ (Finset.univ : Finset (Fin 4)) →
        DifferentiableAt ℝ (fun y => pderiv4 q f (Φ y) * jacobianMat4 Φ y q b) x :=
      fun q _ => (hfq_diff q).mul (hJ_diff q b)
    rw [pderiv4_sum Finset.univ hterm_diff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv4_mul (hfq_diff q) (hJ_diff q b),
        pderiv4_comp_vec4 (hdf_diff q) hΦ_diff a]
    rfl
  have hJ_mul_inv : ∀ m k : Fin 4,
      (∑ c : Fin 4, jacobianMat4 Φ x m c * (jacobianMat4 Φ x)⁻¹ c k) =
        if m = k then 1 else 0 := by
    intro m k
    have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat4 Φ x) hJ) m) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have hentry : ∀ a b : Fin 4,
      pderiv4 a (pderiv4 b (fun z => f (Φ z))) x -
          (∑ c : Fin 4, christoffel4 (pullbackSym2_4 Φ g) x c a b *
            pderiv4 c (fun z => f (Φ z)) x) =
        ∑ p : Fin 4, ∑ q : Fin 4,
          (pderiv4 p (pderiv4 q f) (Φ x) -
            ∑ k : Fin 4, christoffel4 g (Φ x) k p q * pderiv4 k f (Φ x)) *
            jacobianMat4 Φ x p a * jacobianMat4 Φ x q b := by
    intro a b
    rw [hdd_f a b]
    have hchr_sum :
        (∑ c : Fin 4, christoffel4 (pullbackSym2_4 Φ g) x c a b *
            pderiv4 c (fun z => f (Φ z)) x) =
          ∑ m : Fin 4, pderiv4 m f (Φ x) *
            ((∑ p : Fin 4, ∑ q : Fin 4,
                christoffel4 g (Φ x) m p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
              pderiv4 a (pderiv4 b (fun z => Φ z m)) x) := by
      simp_rw [christoffel4_pullback_on hU hV hmaps hΦ hg hg_symm hx hJ hG,
        pderiv4_comp_vec4 hf_diff hΦ_diff]
      have h1 :
          (∑ c : Fin 4,
            (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
                pderiv4 a (pderiv4 b (fun z => Φ z k)) x)) *
            (∑ m : Fin 4, pderiv4 m f (Φ x) * jacobianMat4 Φ x m c)) =
          ∑ m : Fin 4, ∑ k : Fin 4,
            pderiv4 m f (Φ x) *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
                pderiv4 a (pderiv4 b (fun z => Φ z k)) x) *
              (∑ c : Fin 4, jacobianMat4 Φ x m c * (jacobianMat4 Φ x)⁻¹ c k) := by
        let B : Fin 4 → ℝ := fun k =>
          (∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
            pderiv4 a (pderiv4 b (fun z => Φ z k)) x
        change (∑ c : Fin 4, (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * B k) *
            (∑ m : Fin 4, pderiv4 m f (Φ x) * jacobianMat4 Φ x m c)) =
          ∑ m : Fin 4, ∑ k : Fin 4,
            pderiv4 m f (Φ x) * B k *
              (∑ c : Fin 4, jacobianMat4 Φ x m c * (jacobianMat4 Φ x)⁻¹ c k)
        simp only [Fin.sum_univ_four]
        ring
      rw [h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hJ_mul_inv m, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hchr_sum]
    simp only [Fin.sum_univ_four]
    ring
  unfold covHessian4
  simp_rw [hentry]
  let H : Fin 4 → Fin 4 → ℝ := fun p q =>
    pderiv4 p (pderiv4 q f) (Φ x) -
      ∑ k : Fin 4, christoffel4 g (Φ x) k p q * pderiv4 k f (Φ x)
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
      (∑ p : Fin 4, ∑ q : Fin 4, H p q * jacobianMat4 Φ x p μ * jacobianMat4 Φ x q ν) *
        u μ * v ν) =
    ∑ p : Fin 4, ∑ q : Fin 4,
      H p q * (∑ a : Fin 4, jacobianMat4 Φ x p a * u a) *
        (∑ b : Fin 4, jacobianMat4 Φ x q b * v b)
  simp only [Fin.sum_univ_four]
  ring

/-! ### 2. Global collar tubular diffeomorphism around `unitSphere3` -/

namespace RotatingDegenerateVacuumExterior4

/-- Open spherical shell `{u ∈ ℝ³ | |‖u‖ - 1| < r}` of thickness `2 r` around `unitSphere3`. -/
def tubShell3 (r : ℝ) : Set Vec3 :=
  {u : Vec3 | |euclidNorm3 u - 1| < r}

lemma isOpen_tubShell3 (r : ℝ) : IsOpen (tubShell3 r) := by
  have hcont : Continuous (fun u : Vec3 => |euclidNorm3 u - 1|) :=
    ((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs
  exact isOpen_lt hcont continuous_const

lemma unitSphere3_sub_tubShell3 {r : ℝ} (hr : 0 < r) :
    unitSphere3 ⊆ tubShell3 r := by
  intro w hw
  change |euclidNorm3 w - 1| < r
  have hw1 : euclidNormSq3 w = 1 := hw
  simp [euclidNorm3, hw1, hr]

lemma tubShell3_sub_exteriorBall3_half {r : ℝ} (hr : r ≤ 1 / 2) :
    tubShell3 r ⊆ exteriorBall3 (1 / 2 : ℝ) := by
  intro u hu
  change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
  have habs : |euclidNorm3 u - 1| < r := hu
  have hgt : 1 / 2 < euclidNorm3 u := by
    rw [abs_lt] at habs
    linarith
  rw [← sq_euclidNorm3 u]
  nlinarith

/-- Spatial collar tubular map
`Ξ(u) = spatialProj4 (S.transverseJet4 (radialProj3 u) (‖u‖ - 1))` on `exteriorBall3 (1/2)`. -/
def collarTubularMap3 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec3 :=
  spatialProj4 (S.transverseJet4 (radialProj3 u) (euclidNorm3 u - 1))

lemma contDiffOn_collarTubularMap3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.collarTubularMap3 (exteriorBall3 (1 / 2 : ℝ)) := by
  let U : Set Vec3 := exteriorBall3 (1 / 2 : ℝ)
  have hrad_cd : ContDiffOn ℝ (⊤ : ℕ∞) radialProj3 U := contDiffOn_radialProj3
  have hnorm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => euclidNorm3 u - 1) U :=
    contDiffOn_euclidNorm3.sub contDiffOn_const
  have hpair_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => (radialProj3 u, euclidNorm3 u - 1)) U :=
    hrad_cd.prodMk hnorm_cd
  have hpair_maps : MapsTo (fun u : Vec3 => (radialProj3 u, euclidNorm3 u - 1))
      U (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) := fun u hu =>
    ⟨S.unitSphere3_sub_outwardShell3
      (radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hu)), trivial⟩
  have hjet : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => S.transverseJet4 (radialProj3 u) (euclidNorm3 u - 1)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : Vec3 × ℝ => S.transverseJet4 p.1 p.2) ∘
        (fun u : Vec3 => (radialProj3 u, euclidNorm3 u - 1))) U
    exact S.contDiffOn_transverseJet4.comp hpair_cd hpair_maps
  exact contDiff_spatialProj4.comp_contDiffOn hjet

lemma collarTubularMap3_on_unitSphere3 (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) :
    S.collarTubularMap3 w = S.Ψ₃ w := by
  have hw1 : euclidNormSq3 w = 1 := hw
  unfold collarTubularMap3
  rw [radialProj3_eq_self hw]
  have hn : euclidNorm3 w - 1 = 0 := by simp [euclidNorm3, hw1]
  rw [hn, S.transverseJet4_zero, S.spatialProj4_horizonEmbed4]

lemma collarTubularMap3_radial (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) {R : ℝ} (hR : -1 < R) :
    S.collarTubularMap3 ((1 + R) • w) = spatialProj4 (S.transverseJet4 w R) := by
  have hw1 : euclidNormSq3 w = 1 := hw
  have hc : 0 < 1 + R := by linarith
  unfold collarTubularMap3
  rw [radialProj3_smul_pos hc w, radialProj3_eq_self hw]
  have hn : euclidNorm3 ((1 + R) • w) - 1 = R := by
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc)]
    ring
  rw [hn]

lemma fderiv_collarTubularMap3_radial (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) :
    fderiv ℝ S.collarTubularMap3 w w = spatialProj4 (S.outwardNull4 w) := by
  have hw_ext : w ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have hw1 : euclidNormSq3 w = 1 := hw
    rw [hw1]; norm_num
  have hdiff : DifferentiableAt ℝ S.collarTubularMap3 w :=
    ((S.contDiffOn_collarTubularMap3.contDiffAt
      ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hw_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hlin : HasDerivAt (fun R : ℝ => (1 + R) • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
  have hat : HasFDerivAt S.collarTubularMap3 (fderiv ℝ S.collarTubularMap3 w)
      (((1 : ℝ) + 0) • w) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := S.collarTubularMap3)
    (f := fun R : ℝ => (1 + R) • w) hat hlin
  have hev : (fun R : ℝ => S.collarTubularMap3 ((1 + R) • w)) =ᶠ[nhds (0 : ℝ)]
      fun R : ℝ => spatialProj4 (S.transverseJet4 w R) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with R hR
    exact S.collarTubularMap3_radial hw hR
  have hrhs : HasDerivAt (fun R : ℝ => spatialProj4 (S.transverseJet4 w R))
      (spatialProj4 (S.outwardNull4 w)) 0 := by
    refine hasDerivAt_vec3_of_coords fun i => ?_
    have h0 := S.hasDerivAt_transverseJet4_coord w 0 i.succ
    simpa [spatialProj4] using h0
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique hrhs

lemma fderiv_collarTubularMap3_tangent (S : RotatingDegenerateVacuumExterior4)
    {w z : Vec3} (hw : w ∈ unitSphere3) (hz : (∑ i : Fin 3, w i * z i) = 0) :
    fderiv ℝ S.collarTubularMap3 w z = fderiv ℝ S.Ψ₃ w z := by
  have hw_ext : w ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have hw1 : euclidNormSq3 w = 1 := hw
    rw [hw1]; norm_num
  have hw_rin : w ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hw
  have hΞ_diff : DifferentiableAt ℝ S.collarTubularMap3 w :=
    ((S.contDiffOn_collarTubularMap3.contDiffAt
      ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hw_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_diff : DifferentiableAt ℝ S.Ψ₃ w :=
    ((S.contDiffOn_Ψ₃.contDiffAt
      ((isOpen_exteriorBall3 S.r_in).mem_nhds hw_rin)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hγ_hd := hasDerivAt_unitSphere3Curve w z
  have hΞ_at : HasFDerivAt S.collarTubularMap3 (fderiv ℝ S.collarTubularMap3 w)
      (unitSphere3Curve w z 0) := by
    rw [unitSphere3Curve_zero]; exact hΞ_diff.hasFDerivAt
  have hΨ_at : HasFDerivAt S.Ψ₃ (fderiv ℝ S.Ψ₃ w) (unitSphere3Curve w z 0) := by
    rw [unitSphere3Curve_zero]; exact hΨ_diff.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt 0 (l := S.collarTubularMap3)
    (f := unitSphere3Curve w z) hΞ_at hγ_hd
  have h2 := HasFDerivAt.comp_hasDerivAt 0 (l := S.Ψ₃)
    (f := unitSphere3Curve w z) hΨ_at hγ_hd
  have heq : S.collarTubularMap3 ∘ unitSphere3Curve w z = S.Ψ₃ ∘ unitSphere3Curve w z := by
    ext t i
    simp only [Function.comp_apply,
      S.collarTubularMap3_on_unitSphere3 (unitSphere3Curve_mem hw hz t)]
  rw [heq] at h1
  exact h1.unique h2

lemma det_fderiv_collarTubularMap3_ne_zero (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) :
    ((fderiv ℝ S.collarTubularMap3 w : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
  apply det_clm3_ne_zero_of_ker_trivial
  intro v hv
  let c : ℝ := ∑ i : Fin 3, w i * v i
  let z : Vec3 := tangProj3 w v
  have hz_orth : (∑ i : Fin 3, w i * z i) = 0 := tangProj3_orth hw v
  have hv_decomp : v = c • w + z := by
    ext i
    simp [z, tangProj3, c]
  have hfv : c • spatialProj4 (S.outwardNull4 w) + fderiv ℝ S.Ψ₃ w z = 0 := by
    have h1 : fderiv ℝ S.collarTubularMap3 w v = 0 := hv
    rw [hv_decomp, map_add, map_smul,
        S.fderiv_collarTubularMap3_radial hw,
        S.fderiv_collarTubularMap3_tangent hw hz_orth] at h1
    exact h1
  let ρ₃ : Vec3 → ℝ := fun q => (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv q) - 1)
  have hq_Ω : S.Ψ₃ w ∈ S.Ω₃ :=
    S.Ψ₃_maps_ambient (S.unitSphere3_sub_exteriorBall3_r_in hw)
  have hρ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₃ S.Ω₃ :=
    contDiffOn_const.mul
      ((contDiff_euclidNormSq3.comp_contDiffOn S.contDiffOn_Ψ₃_inv).sub contDiffOn_const)
  have hρ₃_diff : DifferentiableAt ℝ ρ₃ (S.Ψ₃ w) :=
    ((hρ₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq_Ω)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hρ_tang : fderiv ℝ ρ₃ (S.Ψ₃ w) (fderiv ℝ S.Ψ₃ w z) = 0 := by
    have hw_rin : w ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hw
    have hΨ_diff : DifferentiableAt ℝ S.Ψ₃ w :=
      ((S.contDiffOn_Ψ₃.contDiffAt
        ((isOpen_exteriorBall3 S.r_in).mem_nhds hw_rin)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨ_γ : HasDerivAt (fun t : ℝ => S.Ψ₃ (unitSphere3Curve w z t))
        (fderiv ℝ S.Ψ₃ w z) 0 := by
      have hat : HasFDerivAt S.Ψ₃ (fderiv ℝ S.Ψ₃ w) (unitSphere3Curve w z 0) := by
        rw [unitSphere3Curve_zero]; exact hΨ_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Ψ₃) (f := unitSphere3Curve w z)
        hat (hasDerivAt_unitSphere3Curve w z)
    have hρ_at : HasFDerivAt ρ₃ (fderiv ℝ ρ₃ (S.Ψ₃ w))
        (S.Ψ₃ (unitSphere3Curve w z 0)) := by
      rw [unitSphere3Curve_zero]; exact hρ₃_diff.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := ρ₃)
      (f := fun t : ℝ => S.Ψ₃ (unitSphere3Curve w z t)) hρ_at hΨ_γ
    have hconst : (ρ₃ ∘ fun t : ℝ => S.Ψ₃ (unitSphere3Curve w z t)) = fun _ => 0 := by
      ext t
      have hm := unitSphere3Curve_mem hw hz_orth t
      have hm_rin := S.unitSphere3_sub_exteriorBall3_r_in hm
      simp only [Function.comp_apply, ρ₃]
      rw [S.Ψ₃_left_inv _ hm_rin]
      have hm1 : euclidNormSq3 (unitSphere3Curve w z t) = 1 := hm
      linarith
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hρ_rad :
      fderiv ℝ ρ₃ (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) =
        dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w) (S.outwardNull4 w) := by
    let p := S.horizonEmbed4 w
    have hsp_p : spatialProj4 p = S.Ψ₃ w := S.spatialProj4_horizonEmbed4 w
    have hd_comp : HasFDerivAt (fun x : Vec4 => ρ₃ (spatialProj4 x))
        ((fderiv ℝ ρ₃ (S.Ψ₃ w)).comp (fderiv ℝ spatialProj4 p)) p := by
      have h1 : HasFDerivAt ρ₃ (fderiv ℝ ρ₃ (S.Ψ₃ w)) (spatialProj4 p) := by
        rw [hsp_p]; exact hρ₃_diff.hasFDerivAt
      exact h1.comp p (contDiff_spatialProj4.differentiable (by simp) p).hasFDerivAt
    have hdef_eq : (fun x : Vec4 => ρ₃ (spatialProj4 x)) = S.horizonDef4 := rfl
    rw [hdef_eq] at hd_comp
    have hsp_lin : fderiv ℝ spatialProj4 p (S.outwardNull4 w) =
        spatialProj4 (S.outwardNull4 w) := by
      let Lsp : Vec4 →L[ℝ] Vec3 :=
        ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
      have hL : HasFDerivAt spatialProj4 Lsp p :=
        hasFDerivAt_pi.mpr fun i => hasFDerivAt_coord4 i.succ p
      rw [hL.fderiv]
      rfl
    unfold dirDeriv4
    rw [← fderiv_apply_eq_sum_pderiv4, hd_comp.fderiv,
        ContinuousLinearMap.comp_apply, hsp_lin]
  have hc0 : c = 0 := by
    have happ := congr_arg (fderiv ℝ ρ₃ (S.Ψ₃ w)) hfv
    rw [map_add, map_smul, map_zero, smul_eq_mul, hρ_tang, add_zero, hρ_rad] at happ
    have hpos : 0 < dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w) (S.outwardNull4 w) :=
      S.dirDeriv4_horizonDef4_outwardNull4_pos hw
    exact (mul_eq_zero.mp happ).resolve_right (ne_of_gt hpos)
  rw [hc0, zero_smul, zero_add] at hfv
  have hw_rin : w ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hw
  have hΨ_diff : DifferentiableAt ℝ S.Ψ₃ w :=
    ((S.contDiffOn_Ψ₃.contDiffAt
      ((isOpen_exteriorBall3 S.r_in).mem_nhds hw_rin)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨinv_diff : DifferentiableAt ℝ S.Ψ₃_inv (S.Ψ₃ w) :=
    ((S.contDiffOn_Ψ₃_inv.contDiffAt (S.isOpen_Ω₃.mem_nhds hq_Ω)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_id : HasFDerivAt (S.Ψ₃_inv ∘ S.Ψ₃)
      ((fderiv ℝ S.Ψ₃_inv (S.Ψ₃ w)).comp (fderiv ℝ S.Ψ₃ w)) w :=
    hΨinv_diff.hasFDerivAt.comp w hΨ_diff.hasFDerivAt
  have hev_id : (S.Ψ₃_inv ∘ S.Ψ₃) =ᶠ[nhds w] id := by
    filter_upwards [(isOpen_exteriorBall3 S.r_in).mem_nhds hw_rin] with u hu
    exact S.Ψ₃_left_inv u hu
  have hid := (hcomp_id.congr_of_eventuallyEq hev_id.symm).unique (hasFDerivAt_id w)
  have hz0 : z = 0 := by
    have h1 := congr_arg (fun L : Vec3 →L[ℝ] Vec3 => L z) hid.symm
    simpa [ContinuousLinearMap.comp_apply, hfv] using h1
  rw [hv_decomp, hc0, hz0, zero_smul, add_zero]

lemma isCompact_closedTubShell3 {r : ℝ} (hr : r ≤ 1 / 2) :
    IsCompact {u : Vec3 | |euclidNorm3 u - 1| ≤ r} := by
  have hsub : {u : Vec3 | |euclidNorm3 u - 1| ≤ r} ⊆
      {u : Vec3 | (1 - r) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + r) ^ 2} := by
    intro u hu
    change |euclidNorm3 u - 1| ≤ r at hu
    change (1 - r) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + r) ^ 2
    rw [abs_le] at hu
    have h1r : 0 ≤ 1 - r := by linarith
    have hn0 : 0 ≤ euclidNorm3 u := euclidNorm3_nonneg u
    rw [← sq_euclidNorm3 u]
    constructor <;> nlinarith
  have hclosed : IsClosed {u : Vec3 | |euclidNorm3 u - 1| ≤ r} := by
    have hcont : Continuous (fun u : Vec3 => |euclidNorm3 u - 1|) :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs
    exact isClosed_le hcont continuous_const
  exact (isCompact_closedShell3 (1 - r) (1 + r)).of_isClosed_subset hclosed hsub

/-- Global smooth collar tubular diffeomorphism `Ξ = S.collarTubularMap3` from an open spherical
shell `tubShell3 r_tub` (`0 < r_tub ≤ 1/4`) onto an open horizon-collar neighborhood
`W_tub ⊆ S.W_col`, mapping `{‖u‖ > 1}` onto `W_tub ∩ S.Q` and `unitSphere3` onto
`S.horizonSection3`. -/
theorem exists_collar_tubular_diffeo (S : RotatingDegenerateVacuumExterior4) :
    ∃ (r_tub : ℝ) (W_tub : Set Vec3) (Ξ_inv : Vec3 → Vec3),
      0 < r_tub ∧ r_tub ≤ 1 / 4 ∧
      IsOpen W_tub ∧ W_tub ⊆ S.W_col ∧ S.horizonSection3 ⊆ W_tub ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv W_tub ∧
      MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub ∧
      MapsTo Ξ_inv W_tub (tubShell3 r_tub) ∧
      (∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u) ∧
      (∀ q ∈ W_tub, S.collarTubularMap3 (Ξ_inv q) = q) ∧
      (∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q)) ∧
      (∀ q ∈ W_tub, q ∈ S.horizonSection3 ↔ euclidNorm3 (Ξ_inv q) = 1) := by
  let Uhalf : Set Vec3 := exteriorBall3 (1 / 2 : ℝ)
  have hUh_open : IsOpen Uhalf := isOpen_exteriorBall3 (1 / 2 : ℝ)
  have hΞ_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.collarTubularMap3 Uhalf :=
    S.contDiffOn_collarTubularMap3
  have hΞ_cont : ContinuousOn S.collarTubularMap3 Uhalf := hΞ_cd.continuousOn
  have hdf_cont : ContinuousOn (fderiv ℝ S.collarTubularMap3) Uhalf :=
    hΞ_cd.continuousOn_fderiv_of_isOpen hUh_open (by simp)
  -- Open neighborhood `U_col ⊆ Uhalf` mapped into `S.W_col` where `det (fderiv Ξ) ≠ 0`
  let U_col : Set Vec3 :=
    {u ∈ Uhalf | S.collarTubularMap3 u ∈ S.W_col ∧
      ((fderiv ℝ S.collarTubularMap3 u : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0}
  have hU_col_open : IsOpen U_col := by
    have h1 : IsOpen {u ∈ Uhalf | S.collarTubularMap3 u ∈ S.W_col} :=
      hΞ_cont.isOpen_inter_preimage hUh_open S.W_col_open
    have hdet_c : ContinuousOn
        (fun u : Vec3 => ((fderiv ℝ S.collarTubularMap3 u : Vec3 →ₗ[ℝ] Vec3).det)) Uhalf :=
      continuous_det_clm3.comp_continuousOn hdf_cont
    have h2 : IsOpen {u ∈ Uhalf |
        ((fderiv ℝ S.collarTubularMap3 u : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0} :=
      hdet_c.isOpen_inter_preimage hUh_open isOpen_ne
    convert h1.inter h2 using 1
    ext u
    exact ⟨fun ⟨hu, hcol, hdet⟩ => ⟨⟨hu, hcol⟩, ⟨hu, hdet⟩⟩,
      fun ⟨⟨hu, hcol⟩, ⟨_, hdet⟩⟩ => ⟨hu, hcol, hdet⟩⟩
  -- Radial horizon-defining pullback `Φ_rad` on `U_col`
  let ρ₃ : Vec3 → ℝ := fun q => (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv q) - 1)
  have hρ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₃ S.Ω₃ :=
    contDiffOn_const.mul
      ((contDiff_euclidNormSq3.comp_contDiffOn S.contDiffOn_Ψ₃_inv).sub contDiffOn_const)
  let Φ_rad : Vec3 → ℝ := fun u => ρ₃ (S.collarTubularMap3 u)
  have hΦ_rad_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_rad U_col :=
    hρ₃_cd.comp (hΞ_cd.mono fun _ hu => hu.1) fun _ hu => S.W_col_sub hu.2.1
  have hrad_deriv_cont : ContinuousOn
      (fun u : Vec3 => fderiv ℝ Φ_rad u (radialProj3 u)) U_col := by
    have hdf_rad : ContinuousOn (fderiv ℝ Φ_rad) U_col :=
      hΦ_rad_cd.continuousOn_fderiv_of_isOpen hU_col_open (by simp)
    have hrad_c : ContinuousOn radialProj3 U_col :=
      contDiffOn_radialProj3.continuousOn.mono fun _ hu => hu.1
    exact hdf_rad.clm_apply hrad_c
  let U_pos : Set Vec3 :=
    {u ∈ U_col | 0 < fderiv ℝ Φ_rad u (radialProj3 u)}
  have hU_pos_open : IsOpen U_pos :=
    hrad_deriv_cont.isOpen_inter_preimage hU_col_open (isOpen_lt continuous_const continuous_id)
  have hS_sub_pos : unitSphere3 ⊆ U_pos := by
    intro w hw
    have hw_uh : w ∈ Uhalf := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have hw1 : euclidNormSq3 w = 1 := hw
      rw [hw1]; norm_num
    have hΞw : S.collarTubularMap3 w = S.Ψ₃ w := S.collarTubularMap3_on_unitSphere3 hw
    have hw_col : S.collarTubularMap3 w ∈ S.W_col := by
      rw [hΞw]; exact S.horizon_sub_collar ⟨w, hw, rfl⟩
    have hw_uc : w ∈ U_col := ⟨hw_uh, hw_col, S.det_fderiv_collarTubularMap3_ne_zero hw⟩
    refine ⟨hw_uc, ?_⟩
    rw [radialProj3_eq_self hw]
    have hΞ_diff : DifferentiableAt ℝ S.collarTubularMap3 w :=
      ((hΞ_cd.contDiffAt (hUh_open.mem_nhds hw_uh)).of_le (by simp)).differentiableAt one_ne_zero
    have hρ_diff : DifferentiableAt ℝ ρ₃ (S.collarTubularMap3 w) :=
      ((hρ₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds (S.W_col_sub hw_col))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt Φ_rad
        ((fderiv ℝ ρ₃ (S.collarTubularMap3 w)).comp (fderiv ℝ S.collarTubularMap3 w)) w :=
      hρ_diff.hasFDerivAt.comp w hΞ_diff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
        S.fderiv_collarTubularMap3_radial hw, hΞw]
    -- Match `dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w) (S.outwardNull4 w)`
    let p := S.horizonEmbed4 w
    have hsp_p : spatialProj4 p = S.Ψ₃ w := S.spatialProj4_horizonEmbed4 w
    have hρ_diff' : DifferentiableAt ℝ ρ₃ (S.Ψ₃ w) := by rwa [← hΞw]
    have hd_comp : HasFDerivAt (fun x : Vec4 => ρ₃ (spatialProj4 x))
        ((fderiv ℝ ρ₃ (S.Ψ₃ w)).comp (fderiv ℝ spatialProj4 p)) p := by
      have h1 : HasFDerivAt ρ₃ (fderiv ℝ ρ₃ (S.Ψ₃ w)) (spatialProj4 p) := by
        rw [hsp_p]; exact hρ_diff'.hasFDerivAt
      exact h1.comp p (contDiff_spatialProj4.differentiable (by simp) p).hasFDerivAt
    have hdef_eq : (fun x : Vec4 => ρ₃ (spatialProj4 x)) = S.horizonDef4 := rfl
    rw [hdef_eq] at hd_comp
    have hsp_lin : fderiv ℝ spatialProj4 p (S.outwardNull4 w) =
        spatialProj4 (S.outwardNull4 w) := by
      let Lsp : Vec4 →L[ℝ] Vec3 :=
        ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
      have hL : HasFDerivAt spatialProj4 Lsp p :=
        hasFDerivAt_pi.mpr fun i => hasFDerivAt_coord4 i.succ p
      rw [hL.fderiv]; rfl
    have heq_dd : fderiv ℝ ρ₃ (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) =
        dirDeriv4 S.horizonDef4 p (S.outwardNull4 w) := by
      unfold dirDeriv4
      rw [← fderiv_apply_eq_sum_pderiv4, hd_comp.fderiv,
          ContinuousLinearMap.comp_apply, hsp_lin]
    rw [heq_dd]
    exact S.dirDeriv4_horizonDef4_outwardNull4_pos hw
  -- Step 1: find `r_a ∈ (0, 1/4]` with `{|‖u‖ - 1| ≤ r_a} ⊆ U_pos`
  have hex_ra : ∃ r_a : ℝ, 0 < r_a ∧ r_a ≤ 1 / 4 ∧
      {u : Vec3 | |euclidNorm3 u - 1| ≤ r_a} ⊆ U_pos := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ 1 / ((n : ℝ) + 4) ∧ u ∉ U_pos := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      obtain ⟨u, hu_sh, hu_not⟩ := Set.not_subset.mp (hno (1 / ((n : ℝ) + 4)) hpos hle)
      exact ⟨u, hu_sh, hu_not⟩
    choose u hu_sh hu_not using hseq
    have hK : IsCompact {v : Vec3 | |euclidNorm3 v - 1| ≤ 1 / 4} :=
      isCompact_closedTubShell3 (by norm_num)
    have hu_in_K : ∀ n : ℕ, u n ∈ {v : Vec3 | |euclidNorm3 v - 1| ≤ 1 / 4} := by
      intro n
      change |euclidNorm3 (u n) - 1| ≤ 1 / 4
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact (hu_sh n).trans hle
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hu_in_K
    have hnorm_cont : Continuous (fun v : Vec3 => |euclidNorm3 v - 1|) :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs
    have hw_abs_lim : Tendsto (fun n : ℕ => |euclidNorm3 (u (φ n)) - 1|) atTop
        (nhds |euclidNorm3 w - 1|) :=
      (hnorm_cont.tendsto w).comp hφ_lim
    have hzero_lim : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 4)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 4)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h1.comp hφ_mono.tendsto_atTop)
    have hw_le0' : |euclidNorm3 w - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hw_abs_lim hzero_lim
        (Eventually.of_forall fun n => hu_sh (φ n))
    have hw_eq1 : euclidNorm3 w = 1 := by
      have h0 : |euclidNorm3 w - 1| = 0 := le_antisymm hw_le0' (abs_nonneg _)
      linarith [abs_eq_zero.mp h0]
    have hw_sph : w ∈ unitSphere3 := by
      change euclidNormSq3 w = 1
      rw [← sq_euclidNorm3 w, hw_eq1]; norm_num
    have hev_in : ∀ᶠ n in atTop, u (φ n) ∈ U_pos :=
      hφ_lim (hU_pos_open.mem_nhds (hS_sub_pos hw_sph))
    obtain ⟨n, hn⟩ := hev_in.exists
    exact hu_not (φ n) hn
  obtain ⟨r_a, hra_pos, hra_le, hra_sub⟩ := hex_ra
  -- Step 2: find `r_tub ∈ (0, r_a]` on which `S.collarTubularMap3` is injective
  have hex_rtub : ∃ r_tub : ℝ, 0 < r_tub ∧ r_tub ≤ r_a ∧
      Set.InjOn S.collarTubularMap3 {u : Vec3 | |euclidNorm3 u - 1| ≤ r_tub} := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u₁ u₂ : Vec3,
        |euclidNorm3 u₁ - 1| ≤ r_a / ((n : ℝ) + 1) ∧
        |euclidNorm3 u₂ - 1| ≤ r_a / ((n : ℝ) + 1) ∧
        S.collarTubularMap3 u₁ = S.collarTubularMap3 u₂ ∧ u₁ ≠ u₂ := by
      intro n
      have hpos : 0 < r_a / ((n : ℝ) + 1) := div_pos hra_pos (by positivity)
      have hle : r_a / ((n : ℝ) + 1) ≤ r_a :=
        div_le_self (le_of_lt hra_pos) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
      have hnot_inj := hno (r_a / ((n : ℝ) + 1)) hpos hle
      rw [Set.InjOn] at hnot_inj
      push Not at hnot_inj
      obtain ⟨u₁, hu₁, u₂, hu₂, heq, hne⟩ := hnot_inj
      exact ⟨u₁, u₂, hu₁, hu₂, heq, hne⟩
    choose u₁ u₂ hu₁ hu₂ heq hne using hseq
    have hKa : IsCompact {v : Vec3 | |euclidNorm3 v - 1| ≤ r_a} :=
      isCompact_closedTubShell3 (hra_le.trans (by norm_num))
    have hu₁_K : ∀ n : ℕ, u₁ n ∈ {v : Vec3 | |euclidNorm3 v - 1| ≤ r_a} := fun n =>
      (hu₁ n).trans (div_le_self (le_of_lt hra_pos)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]))
    have hu₂_K : ∀ n : ℕ, u₂ n ∈ {v : Vec3 | |euclidNorm3 v - 1| ≤ r_a} := fun n =>
      (hu₂ n).trans (div_le_self (le_of_lt hra_pos)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]))
    obtain ⟨w₁, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := hKa.tendsto_subseq hu₁_K
    obtain ⟨w₂, _, φ₂, hφ₂_mono, hφ₂_lim⟩ := hKa.tendsto_subseq (fun n => hu₂_K (φ₁ n))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
    have h₁_lim : Tendsto (u₁ ∘ ψ) atTop (nhds w₁) := hφ₁_lim.comp hφ₂_mono.tendsto_atTop
    have h₂_lim : Tendsto (u₂ ∘ ψ) atTop (nhds w₂) := hφ₂_lim
    have hnorm_cont : Continuous (fun v : Vec3 => |euclidNorm3 v - 1|) :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs
    have hzero_lim : Tendsto (fun n : ℕ => r_a / (((ψ n : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := r_a)).div_atTop (h1.comp hψ_mono.tendsto_atTop)
    have hw₁_sph : w₁ ∈ unitSphere3 := by
      have hle0 : |euclidNorm3 w₁ - 1| ≤ 0 :=
        le_of_tendsto_of_tendsto ((hnorm_cont.tendsto w₁).comp h₁_lim) hzero_lim
          (Eventually.of_forall fun n => hu₁ (ψ n))
      have heq1 : euclidNorm3 w₁ = 1 := by
        linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
      change euclidNormSq3 w₁ = 1
      rw [← sq_euclidNorm3 w₁, heq1]; norm_num
    have hw₂_sph : w₂ ∈ unitSphere3 := by
      have hle0 : |euclidNorm3 w₂ - 1| ≤ 0 :=
        le_of_tendsto_of_tendsto ((hnorm_cont.tendsto w₂).comp h₂_lim) hzero_lim
          (Eventually.of_forall fun n => hu₂ (ψ n))
      have heq1 : euclidNorm3 w₂ = 1 := by
        linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
      change euclidNormSq3 w₂ = 1
      rw [← sq_euclidNorm3 w₂, heq1]; norm_num
    have hw₁_uh : w₁ ∈ Uhalf := (hS_sub_pos hw₁_sph).1.1
    have hw₂_uh : w₂ ∈ Uhalf := (hS_sub_pos hw₂_sph).1.1
    have hΞ₁_lim : Tendsto (fun n => S.collarTubularMap3 (u₁ (ψ n))) atTop
        (nhds (S.collarTubularMap3 w₁)) :=
      (hΞ_cont.continuousAt (hUh_open.mem_nhds hw₁_uh)).tendsto.comp h₁_lim
    have hΞ₂_lim : Tendsto (fun n => S.collarTubularMap3 (u₂ (ψ n))) atTop
        (nhds (S.collarTubularMap3 w₂)) :=
      (hΞ_cont.continuousAt (hUh_open.mem_nhds hw₂_uh)).tendsto.comp h₂_lim
    have hΞ_eq : S.collarTubularMap3 w₁ = S.collarTubularMap3 w₂ := by
      have heq_fn : (fun n => S.collarTubularMap3 (u₁ (ψ n))) =
          fun n => S.collarTubularMap3 (u₂ (ψ n)) := funext fun n => heq (ψ n)
      rw [heq_fn] at hΞ₁_lim
      exact tendsto_nhds_unique hΞ₁_lim hΞ₂_lim
    have hw_eq : w₁ = w₂ := by
      rw [S.collarTubularMap3_on_unitSphere3 hw₁_sph,
          S.collarTubularMap3_on_unitSphere3 hw₂_sph] at hΞ_eq
      have h1 := S.Ψ₃_left_inv w₁ (S.unitSphere3_sub_exteriorBall3_r_in hw₁_sph)
      have h2 := S.Ψ₃_left_inv w₂ (S.unitSphere3_sub_exteriorBall3_r_in hw₂_sph)
      rw [← h1, ← h2, hΞ_eq]
    subst hw_eq
    obtain ⟨U', _, G, hU'_open, hw₁_U', _, _, _, _, _, _, hG_left, _⟩ :=
      exists_smooth_local_inverse3 hUh_open hΞ_cd hw₁_uh
        (S.det_fderiv_collarTubularMap3_ne_zero hw₁_sph)
    have hev₁ : ∀ᶠ n in atTop, u₁ (ψ n) ∈ U' := h₁_lim (hU'_open.mem_nhds hw₁_U')
    have hev₂ : ∀ᶠ n in atTop, u₂ (ψ n) ∈ U' := h₂_lim (hU'_open.mem_nhds hw₁_U')
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    have hu_eq : u₁ (ψ n) = u₂ (ψ n) := by
      rw [← hG_left _ hn₁, ← hG_left _ hn₂, heq (ψ n)]
    exact hne (ψ n) hu_eq
  obtain ⟨r_tub, hrt_pos, hrt_le_a, hinj_closed⟩ := hex_rtub
  have hrt_le_q : r_tub ≤ 1 / 4 := hrt_le_a.trans hra_le
  let Sh : Set Vec3 := tubShell3 r_tub
  have hSh_open : IsOpen Sh := isOpen_tubShell3 r_tub
  have hSh_sub_closed : Sh ⊆ {u : Vec3 | |euclidNorm3 u - 1| ≤ r_tub} :=
    fun _ (hu : |euclidNorm3 _ - 1| < r_tub) => le_of_lt hu
  have hSh_sub_pos : Sh ⊆ U_pos := fun _ (hu : |euclidNorm3 _ - 1| < r_tub) =>
    hra_sub ((le_of_lt hu).trans hrt_le_a)
  have hinj : Set.InjOn S.collarTubularMap3 Sh := hinj_closed.mono hSh_sub_closed
  let W_tub : Set Vec3 := S.collarTubularMap3 '' Sh
  let Ξ_inv : Vec3 → Vec3 := Function.invFunOn S.collarTubularMap3 Sh
  have hmaps_fwd : MapsTo S.collarTubularMap3 Sh W_tub := mapsTo_image _ _
  have hleft : ∀ u ∈ Sh, Ξ_inv (S.collarTubularMap3 u) = u :=
    fun u hu => hinj.leftInvOn_invFunOn hu
  have hright_and_mem : ∀ q ∈ W_tub, Ξ_inv q ∈ Sh ∧ S.collarTubularMap3 (Ξ_inv q) = q := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hleft u hu]
    exact ⟨hu, rfl⟩
  have hmaps_inv : MapsTo Ξ_inv W_tub Sh := fun q hq => (hright_and_mem q hq).1
  have hright : ∀ q ∈ W_tub, S.collarTubularMap3 (Ξ_inv q) = q :=
    fun q hq => (hright_and_mem q hq).2
  -- Local smooth inverse around every `q ∈ W_tub` proves `IsOpen W_tub` and `ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv`
  have hloc_inv : ∀ q₀ ∈ W_tub, ∃ (V' : Set Vec3) (G : Vec3 → Vec3),
      IsOpen V' ∧ q₀ ∈ V' ∧ V' ⊆ W_tub ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V' ∧ ∀ y ∈ V', Ξ_inv y = G y := by
    intro q₀ hq₀
    let u₀ : Vec3 := Ξ_inv q₀
    have hu₀_sh : u₀ ∈ Sh := hmaps_inv hq₀
    have hΞ_u₀ : S.collarTubularMap3 u₀ = q₀ := hright q₀ hq₀
    have hu₀_pos : u₀ ∈ U_pos := hSh_sub_pos hu₀_sh
    obtain ⟨U', V', G, _, _, hU'_sub, hV'_open, hq₀_V', hG_cd, _, hG_maps, _, hG_right⟩ :=
      exists_smooth_local_inverse3 hSh_open (hΞ_cd.mono fun _ hu => (hSh_sub_pos hu).1.1)
        hu₀_sh hu₀_pos.1.2.2
    rw [hΞ_u₀] at hq₀_V'
    have hV'_sub : V' ⊆ W_tub := fun y hy =>
      ⟨G y, hU'_sub (hG_maps hy), hG_right y hy⟩
    refine ⟨V', G, hV'_open, hq₀_V', hV'_sub, hG_cd, fun y hy => ?_⟩
    have hGy_sh : G y ∈ Sh := hU'_sub (hG_maps hy)
    calc
      Ξ_inv y = Ξ_inv (S.collarTubularMap3 (G y)) := by rw [hG_right y hy]
      _ = G y := hleft (G y) hGy_sh
  have hW_open : IsOpen W_tub := by
    rw [isOpen_iff_mem_nhds]
    intro q₀ hq₀
    obtain ⟨V', _, hV'_open, hq₀_V', hV'_sub, _, _⟩ := hloc_inv q₀ hq₀
    exact Filter.mem_of_superset (hV'_open.mem_nhds hq₀_V') hV'_sub
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv W_tub := by
    intro q₀ hq₀
    obtain ⟨V', G, hV'_open, hq₀_V', _, hG_cd, hG_eq⟩ := hloc_inv q₀ hq₀
    have hev : Ξ_inv =ᶠ[nhds q₀] G := by
      filter_upwards [hV'_open.mem_nhds hq₀_V'] with y hy
      exact hG_eq y hy
    exact ((hG_cd.contDiffAt (hV'_open.mem_nhds hq₀_V')).congr_of_eventuallyEq hev).contDiffWithinAt
  have hW_sub_col : W_tub ⊆ S.W_col := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hSh_sub_pos hu).1.2.1
  have hH_sub_W : S.horizonSection3 ⊆ W_tub := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, unitSphere3_sub_tubShell3 hrt_pos hw, S.collarTubularMap3_on_unitSphere3 hw⟩
  -- Radial strict monotonicity of `Φ_rad ((1 + t) • w)` on `(-r_tub, r_tub)` characterizes `S.Q` and `∂Q`
  have hΦ_rad_sign : ∀ u ∈ Sh,
      (0 < Φ_rad u ↔ 1 < euclidNorm3 u) ∧ (Φ_rad u = 0 ↔ euclidNorm3 u = 1) := by
    intro u hu
    have hu_uh : u ∈ Uhalf := (hSh_sub_pos hu).1.1
    have hnorm_pos : 0 < euclidNorm3 u := euclidNorm3_pos_of_mem_exteriorBall3 hu_uh
    let w : Vec3 := radialProj3 u
    have hw_sph : w ∈ unitSphere3 :=
      radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hu_uh)
    have hw1 : euclidNormSq3 w = 1 := hw_sph
    let R : ℝ := euclidNorm3 u - 1
    have hR_abs : |R| < r_tub := hu
    have hu_eq : (1 + R) • w = u := by
      dsimp only [R, w, radialProj3]
      rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul]
    let g_rad : ℝ → ℝ := fun t => Φ_rad ((1 + t) • w)
    have hg0 : g_rad 0 = 0 := by
      dsimp only [g_rad, Φ_rad, ρ₃]
      rw [add_zero, one_smul, S.collarTubularMap3_on_unitSphere3 hw_sph,
          S.Ψ₃_left_inv w (S.unitSphere3_sub_exteriorBall3_r_in hw_sph), hw1]
      ring
    have hmem_t : ∀ t ∈ Set.Ioo (-r_tub) r_tub, (1 + t) • w ∈ Sh := by
      intro t ht
      change |euclidNorm3 ((1 + t) • w) - 1| < r_tub
      have hc : 0 < 1 + t := by linarith [ht.1, hrt_le_q]
      unfold euclidNorm3
      rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc),
          add_sub_cancel_left, abs_lt]
      exact ht
    have hg_deriv : ∀ t ∈ Set.Ioo (-r_tub) r_tub,
        HasDerivAt g_rad (fderiv ℝ Φ_rad ((1 + t) • w) (radialProj3 ((1 + t) • w))) t := by
      intro t ht
      have htw_pos : (1 + t) • w ∈ U_pos := hSh_sub_pos (hmem_t t ht)
      have hc : 0 < 1 + t := by linarith [ht.1, hrt_le_q]
      have hrad_tw : radialProj3 ((1 + t) • w) = w := by
        rw [radialProj3_smul_pos hc w, radialProj3_eq_self hw_sph]
      rw [hrad_tw]
      have hΦ_diff : DifferentiableAt ℝ Φ_rad ((1 + t) • w) :=
        ((hΦ_rad_cd.contDiffAt (hU_col_open.mem_nhds htw_pos.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hlin : HasDerivAt (fun s : ℝ => (1 + s) • w) w t := by
        simpa using ((hasDerivAt_id t).const_add 1).smul_const w
      exact HasFDerivAt.comp_hasDerivAt t (l := Φ_rad)
        (f := fun s : ℝ => (1 + s) • w) hΦ_diff.hasFDerivAt hlin
    have hg_mono : StrictMonoOn g_rad (Set.Ioo (-r_tub) r_tub) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo (-r_tub) r_tub)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        rw [(hg_deriv t ht).deriv]
        exact (hSh_sub_pos (hmem_t t ht)).2
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-r_tub) r_tub := ⟨by linarith, hrt_pos⟩
    have hR_in : R ∈ Set.Ioo (-r_tub) r_tub := abs_lt.mp hR_abs
    have hgR : g_rad R = Φ_rad u := by dsimp only [g_rad]; rw [hu_eq]
    constructor
    · rw [← hgR, ← hg0]
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        have hR_le : R ≤ 0 := by dsimp only [R]; linarith
        rcases eq_or_lt_of_le hR_le with hR0 | hR_lt
        · rw [hR0] at hlt; exact lt_irrefl _ hlt
        · exact not_lt_of_gt hlt (hg_mono hR_in h0_in hR_lt)
      · intro hgt
        have hR_pos : 0 < R := by dsimp only [R]; linarith
        exact hg_mono h0_in hR_in hR_pos
    · rw [← hgR, ← hg0]
      constructor
      · intro heq
        have hR0 : R = 0 := hg_mono.injOn hR_in h0_in heq
        dsimp only [R] at hR0; linarith
      · intro heq1
        have hR0 : R = 0 := by dsimp only [R]; linarith
        rw [hR0]
  refine ⟨r_tub, W_tub, Ξ_inv, hrt_pos, hrt_le_q, hW_open, hW_sub_col, hH_sub_W,
    hinv_cd, hmaps_fwd, hmaps_inv, hleft, hright, ?_, ?_⟩
  · intro q hq
    have hu_sh : Ξ_inv q ∈ Sh := hmaps_inv hq
    have hΞq : S.collarTubularMap3 (Ξ_inv q) = q := hright q hq
    have hq_Ω : q ∈ S.Ω₃ := S.W_col_sub (hW_sub_col hq)
    rw [S.mem_Q_iff q]
    have hsign := (hΦ_rad_sign (Ξ_inv q) hu_sh).1
    dsimp only [Φ_rad, ρ₃] at hsign
    rw [hΞq] at hsign
    constructor
    · intro ⟨_, hgt⟩
      change (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) at hgt
      exact hsign.mp (by linarith)
    · intro hgt
      refine ⟨hq_Ω, ?_⟩
      change (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q)
      linarith [hsign.mpr hgt]
  · intro q hq
    have hu_sh : Ξ_inv q ∈ Sh := hmaps_inv hq
    have hΞq : S.collarTubularMap3 (Ξ_inv q) = q := hright q hq
    have hq_Ω : q ∈ S.Ω₃ := S.W_col_sub (hW_sub_col hq)
    have hsign := (hΦ_rad_sign (Ξ_inv q) hu_sh).2
    dsimp only [Φ_rad, ρ₃] at hsign
    rw [hΞq] at hsign
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_rin := S.unitSphere3_sub_exteriorBall3_r_in hw
      have hw1 : euclidNormSq3 w = 1 := hw
      exact hsign.mp (by rw [S.Ψ₃_left_inv w hw_rin, hw1]; ring)
    · intro heq1
      have h0 := hsign.mpr heq1
      have hnorm1 : euclidNormSq3 (S.Ψ₃_inv q) = 1 := by linarith
      exact ⟨S.Ψ₃_inv q, hnorm1, S.Ψ₃_right_inv q hq_Ω⟩

/-! ### 3. `S¹`-invariant sub-collars and `S¹`-averaged NHEK collar function -/

lemma contDiffOn_spatialFlow3_vec (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ S.W_col) :=
  contDiffOn_pi.mpr fun i => S.contDiffOn_spatialFlow3 i

lemma spatialFlow3_periodic (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.W_col) :
    Function.Periodic (fun α : ℝ => S.spatialFlow3 α q) (2 * Real.pi) := by
  intro α
  change S.spatialFlow3 (α + 2 * Real.pi) q = S.spatialFlow3 α q
  rw [add_comm α (2 * Real.pi),
      S.spatialFlow3_add (2 * Real.pi) α hq,
      S.spatialFlow3_period (S.spatialFlow3_maps α hq)]

lemma spatialFlow3_int_mul_period (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.W_col) (m : ℤ) (γ : ℝ) :
    S.spatialFlow3 ((m : ℝ) * (2 * Real.pi) + γ) q = S.spatialFlow3 γ q := by
  rw [add_comm]
  exact (S.spatialFlow3_periodic hq).int_mul m γ

lemma spatialFlow3_preserves_Q_inter_collar (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq_col : q ∈ S.W_col) (hq_Q : q ∈ S.Q) :
    S.spatialFlow3 α q ∈ S.Q := by
  let f : ℝ → ℝ := fun t => euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 t q)) - 1
  have hf_cont : Continuous f := by
    have hflow_c : Continuous (fun t : ℝ => S.spatialFlow3 t q) := by
      have hp : ContinuousOn (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
          ((Set.univ : Set ℝ) ×ˢ S.W_col) := S.contDiffOn_spatialFlow3_vec.continuousOn
      exact hp.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, hq_col⟩
    have hinv_c : Continuous (fun t : ℝ => S.Ψ₃_inv (S.spatialFlow3 t q)) :=
      S.continuousOn_Ψ₃_inv.comp_continuous hflow_c fun t =>
        S.W_col_sub (S.spatialFlow3_maps t hq_col)
    exact (continuous_euclidNormSq3.comp hinv_c).sub continuous_const
  have hf0 : 0 < f 0 := by
    dsimp only [f]
    rw [S.spatialFlow3_zero hq_col]
    have hgt : (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) := ((S.mem_Q_iff q).mp hq_Q).2
    linarith
  have hf_ne0 : ∀ t : ℝ, f t ≠ 0 := by
    intro t ht
    dsimp only [f] at ht
    have hnorm1 : euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 t q)) = 1 := by linarith
    have hmem_H : S.spatialFlow3 t q ∈ S.horizonSection3 :=
      ⟨S.Ψ₃_inv (S.spatialFlow3 t q), hnorm1,
        S.Ψ₃_right_inv _ (S.W_col_sub (S.spatialFlow3_maps t hq_col))⟩
    have hback := S.spatialFlow3_preserves_horizon (-t) hmem_H
    rw [← S.spatialFlow3_add (-t) t hq_col, neg_add_cancel, S.spatialFlow3_zero hq_col] at hback
    rcases hback with ⟨w, hw, hqw⟩
    have hw_rin := S.unitSphere3_sub_exteriorBall3_r_in hw
    have hw1 : euclidNormSq3 w = 1 := hw
    have hq_gt : (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) := ((S.mem_Q_iff q).mp hq_Q).2
    rw [← hqw, S.Ψ₃_left_inv w hw_rin, hw1] at hq_gt
    norm_num at hq_gt
  have hpos_α : 0 < f α := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hf_ne0 α heq
    · have h0_mem : (0 : ℝ) ∈ Set.uIcc (f α) (f 0) :=
        Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt hlt, le_of_lt hf0⟩)
      have himg := intermediate_value_uIcc (a := α) (b := 0) hf_cont.continuousOn h0_mem
      rcases himg with ⟨t, _, hft⟩
      exact hf_ne0 t hft
  rw [S.mem_Q_iff]
  refine ⟨S.W_col_sub (S.spatialFlow3_maps α hq_col), ?_⟩
  change (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 α q))
  dsimp only [f] at hpos_α; linarith

lemma spatialFlow3_preserves_lt_one (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq_col : q ∈ S.W_col)
    (hlt : euclidNormSq3 (S.Ψ₃_inv q) < 1) :
    euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 α q)) < 1 := by
  let f : ℝ → ℝ := fun t => euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 t q)) - 1
  have hf_cont : Continuous f := by
    have hflow_c : Continuous (fun t : ℝ => S.spatialFlow3 t q) := by
      have hp : ContinuousOn (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
          ((Set.univ : Set ℝ) ×ˢ S.W_col) := S.contDiffOn_spatialFlow3_vec.continuousOn
      exact hp.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, hq_col⟩
    have hinv_c : Continuous (fun t : ℝ => S.Ψ₃_inv (S.spatialFlow3 t q)) :=
      S.continuousOn_Ψ₃_inv.comp_continuous hflow_c fun t =>
        S.W_col_sub (S.spatialFlow3_maps t hq_col)
    exact (continuous_euclidNormSq3.comp hinv_c).sub continuous_const
  have hf0 : f 0 < 0 := by
    dsimp only [f]
    rw [S.spatialFlow3_zero hq_col]
    linarith
  have hf_ne0 : ∀ t : ℝ, f t ≠ 0 := by
    intro t ht
    dsimp only [f] at ht
    have hnorm1 : euclidNormSq3 (S.Ψ₃_inv (S.spatialFlow3 t q)) = 1 := by linarith
    have hmem_H : S.spatialFlow3 t q ∈ S.horizonSection3 :=
      ⟨S.Ψ₃_inv (S.spatialFlow3 t q), hnorm1,
        S.Ψ₃_right_inv _ (S.W_col_sub (S.spatialFlow3_maps t hq_col))⟩
    have hback := S.spatialFlow3_preserves_horizon (-t) hmem_H
    rw [← S.spatialFlow3_add (-t) t hq_col, neg_add_cancel, S.spatialFlow3_zero hq_col] at hback
    rcases hback with ⟨w, hw, hqw⟩
    have hw_rin := S.unitSphere3_sub_exteriorBall3_r_in hw
    have hw1 : euclidNormSq3 w = 1 := hw
    rw [← hqw, S.Ψ₃_left_inv w hw_rin, hw1] at hlt
    exact lt_irrefl _ hlt
  have hneg_α : f α < 0 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hf_ne0 α heq.symm
    · have h0_mem : (0 : ℝ) ∈ Set.uIcc (f 0) (f α) :=
        Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt hf0, le_of_lt hgt⟩)
      have himg := intermediate_value_uIcc (a := 0) (b := α) hf_cont.continuousOn h0_mem
      rcases himg with ⟨t, _, hft⟩
      exact hf_ne0 t hft
  dsimp only [f] at hneg_α
  linarith

/-- Given any open subset `W₀ ⊆ S.W_col`, its `S¹`-swept core
`{q ∈ S.W_col | ∀ α ∈ [0, 2π], S.spatialFlow3 α q ∈ W₀}` is open, `S¹`-invariant under all
`α ∈ ℝ`, contained in `W₀`, and contains every `S.spatialFlow3`-invariant point/subset of `W₀`. -/
lemma isOpen_flowCore3 (S : RotatingDegenerateVacuumExterior4)
    {W₀ : Set Vec3} (hW₀_open : IsOpen W₀) (_hW₀_sub : W₀ ⊆ S.W_col) :
    let W_inv := {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ W₀}
    IsOpen W_inv ∧ W_inv ⊆ W₀ ∧
      (∀ β : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 β q ∈ W_inv) := by
  intro W_inv
  have hsub : W_inv ⊆ W₀ := by
    intro q ⟨hq_col, hq_all⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨le_rfl, le_of_lt (mul_pos two_pos Real.pi_pos)⟩
    simpa [S.spatialFlow3_zero hq_col] using hq_all 0 h0
  have hinv : ∀ β : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 β q ∈ W_inv := by
    intro β q ⟨hq_col, hq_all⟩
    refine ⟨S.spatialFlow3_maps β hq_col, fun α _ => ?_⟩
    rw [← S.spatialFlow3_add α β hq_col]
    let P : ℝ := 2 * Real.pi
    have hP_pos : 0 < P := mul_pos two_pos Real.pi_pos
    let m : ℤ := Int.floor ((α + β) / P)
    let γ : ℝ := (α + β) - (m : ℝ) * P
    have hdecomp : α + β = (m : ℝ) * P + γ := by dsimp only [γ]; ring
    have hγ_ge : 0 ≤ γ := by
      dsimp only [γ, m]
      have hle := Int.floor_le ((α + β) / P)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hP_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hP_pos)] at hmul
      linarith
    have hγ_le : γ ≤ P := by
      dsimp only [γ, m]
      have hlt := Int.lt_floor_add_one ((α + β) / P)
      have hmul := mul_lt_mul_of_pos_right hlt hP_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hP_pos), add_mul, one_mul] at hmul
      linarith
    rw [hdecomp, S.spatialFlow3_int_mul_period hq_col m γ]
    exact hq_all γ ⟨hγ_ge, hγ_le⟩
  have hopen : IsOpen W_inv := by
    rw [isOpen_iff_mem_nhds]
    intro q₀ ⟨hq₀_col, hq₀_all⟩
    let U_prod : Set (ℝ × Vec3) := (Set.univ : Set ℝ) ×ˢ S.W_col
    have hUp_open : IsOpen U_prod := isOpen_univ.prod S.W_col_open
    have hF_cont : ContinuousOn (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2) U_prod :=
      S.contDiffOn_spatialFlow3_vec.continuousOn
    let O_pre : Set (ℝ × Vec3) :=
      {p ∈ U_prod | S.spatialFlow3 p.1 p.2 ∈ W₀}
    have hO_open : IsOpen O_pre := hF_cont.isOpen_inter_preimage hUp_open hW₀_open
    have hslice : Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({q₀} : Set Vec3) ⊆ O_pre := by
      rintro ⟨α, q⟩ ⟨hα, hq⟩
      have hqq₀ : q = q₀ := Set.mem_singleton_iff.mp hq
      subst hqq₀
      exact ⟨⟨trivial, hq₀_col⟩, hq₀_all α hα⟩
    -- Tube lemma via `generalized_tube_lemma`: compact `[0, 2π]` × compact `{q₀}` inside open `O_pre`
    obtain ⟨U₁, V₁, _, hV₁_open, hI_sub, hq₀_sub, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hO_open hslice
    have hq₀_V₁ : q₀ ∈ V₁ := hq₀_sub (Set.mem_singleton q₀)
    filter_upwards [(hV₁_open.inter S.W_col_open).mem_nhds ⟨hq₀_V₁, hq₀_col⟩] with q ⟨hq_V₁, hq_col⟩
    refine ⟨hq_col, fun α hα => ?_⟩
    have hp_mem : (α, q) ∈ U₁ ×ˢ V₁ := ⟨hI_sub hα, hq_V₁⟩
    exact (hprod_sub hp_mem).2
  exact ⟨hopen, hsub, hinv⟩

lemma fderiv_spatialFlow3_outwardNull4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ unitSphere3) :
    fderiv ℝ (S.spatialFlow3 α) (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) =
      spatialProj4 (S.outwardNull4 (S.sphereFlow3 α w)) := by
  let p := S.horizonEmbed4 w
  let q₀ := S.Ψ₃ w
  let L := S.outwardNull4 w
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hq₀_col : q₀ ∈ S.W_col := hp_col
  have hp_eq : spacetimePoint4 (p 0) q₀ = p := by
    have hsp : spatialProj4 p = q₀ := S.spatialProj4_horizonEmbed4 w
    rw [← hsp, spacetimePoint4_eta]
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) := isOpen_stationaryCylinder4 S.W_col_open
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.Φ_col α) (stationaryCylinder4 S.W_col) := by
    rw [contDiffOn_pi]
    intro μ
    exact (S.periodic_collar_flow.flow_smooth μ).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
  have hΦ_diff : DifferentiableAt ℝ (S.Φ_col α) p :=
    ((hΦ_cd.contDiffAt (hU_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
  -- Express `S.spatialFlow3 α q = spatialProj4 (S.Φ_col α (spacetimePoint4 (p 0) q))` on `S.W_col`
  have hev_flow : S.spatialFlow3 α =ᶠ[nhds q₀]
      (spatialProj4 ∘ S.Φ_col α ∘ spacetimePoint4 (p 0)) := by
    filter_upwards [S.W_col_open.mem_nhds hq₀_col] with q hq
    have hpt_col : spacetimePoint4 (p 0) q ∈ stationaryCylinder4 S.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 S.W_col (p 0) q).mpr hq
    simp only [Function.comp_apply]
    rw [S.spatialProj4_Φ_col α hpt_col]
    rfl
  let L_lift : Vec3 →L[ℝ] Vec4 :=
    ContinuousLinearMap.pi fun μ : Fin 4 =>
      Fin.cases (0 : Vec3 →L[ℝ] ℝ) (fun i => coordCLM3 i) μ
  have hlift_hd : HasFDerivAt (spacetimePoint4 (p 0)) L_lift q₀ := by
    rw [hasFDerivAt_pi]
    intro μ
    cases μ using Fin.cases with
    | zero =>
      simpa [spacetimePoint4, L_lift] using hasFDerivAt_const (p 0) q₀
    | succ i =>
      change HasFDerivAt (fun q : Vec3 => coordCLM3 i q) (coordCLM3 i) q₀
      exact (coordCLM3 i).hasFDerivAt
  let L_sp : Vec4 →L[ℝ] Vec3 :=
    ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
  have hsp_hd : HasFDerivAt spatialProj4 L_sp (S.Φ_col α p) :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_coord4 i.succ (S.Φ_col α p)
  have hΦ_at : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) p)
      (spacetimePoint4 (p 0) q₀) := by
    rw [hp_eq]; exact hΦ_diff.hasFDerivAt
  have hsp_at : HasFDerivAt spatialProj4 L_sp
      (S.Φ_col α (spacetimePoint4 (p 0) q₀)) := by
    rw [hp_eq]; exact hsp_hd
  have hcomp_hd : HasFDerivAt (S.spatialFlow3 α)
      (L_sp.comp ((fderiv ℝ (S.Φ_col α) p).comp L_lift)) q₀ :=
    (HasFDerivAt.comp q₀ hsp_at (HasFDerivAt.comp q₀ hΦ_at hlift_hd)).congr_of_eventuallyEq hev_flow
  rw [hcomp_hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hlift_v : L_lift (spatialProj4 L) = L - (L 0) • stationaryVec4 p := by
    ext μ
    cases μ using Fin.cases with
    | zero =>
      simp [L_lift, stationaryVec4, basisVec4]
    | succ i =>
      simp [L_lift, coordCLM3, spatialProj4, stationaryVec4, basisVec4]
  rw [hlift_v, map_sub, map_smul,
      S.fderiv_Φ_col_outwardNull4 α hw,
      S.fderiv_Φ_col_stationaryVec4 α hp_col,
      map_sub, map_smul]
  have hsp_stat : L_sp (stationaryVec4 (S.Φ_col α p)) = 0 := by
    ext i
    simp [L_sp, coordCLM4, stationaryVec4, basisVec4]
  rw [hsp_stat, smul_zero, sub_zero]
  rfl

/-! ### 4. Bochner symmetry-axis ray inside any open horizon collar -/

/-- At any horizon fixed point `w_pole ∈ unitSphere3` of `S.sphereFlow3` (`S.sphereGen3 w_pole = 0`)
and inside any open neighborhood `W₀ ⊆ S.W_col` of `S.Ψ₃ w_pole`, Bochner `S¹`-linearization of
`S.spatialFlow3` produces a smooth symmetry-axis curve `γ_ax : ℝ → Vec3` emanating from
`S.Ψ₃ w_pole` with initial tangent `spatialProj4 (S.outwardNull4 w_pole)`, entering `S.Q` for
`s ∈ (0, δ_ax)`, along which `S.Z_col (spacetimePoint4 0 (γ_ax s)) = 0`. -/
theorem exists_axis_curve_in_collar (S : RotatingDegenerateVacuumExterior4)
    {w_pole : Vec3} (hw_pole : w_pole ∈ unitSphere3)
    (hz_pole : S.sphereGen3 w_pole = 0)
    {W₀ : Set Vec3} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ S.W_col)
    (hq₀_W₀ : S.Ψ₃ w_pole ∈ W₀) :
    ∃ (δ_ax : ℝ) (γ_ax : ℝ → Vec3),
      0 < δ_ax ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ_ax (Metric.ball 0 δ_ax) ∧
      γ_ax 0 = S.Ψ₃ w_pole ∧
      HasDerivAt γ_ax (spatialProj4 (S.outwardNull4 w_pole)) 0 ∧
      (∀ s ∈ Metric.ball 0 δ_ax,
        γ_ax s ∈ W₀ ∧ S.Z_col (spacetimePoint4 0 (γ_ax s)) = 0) ∧
      (∀ s ∈ Set.Ioo 0 δ_ax, γ_ax s ∈ S.Q) := by
  let q₀ : Vec3 := S.Ψ₃ w_pole
  have hq₀_col : q₀ ∈ S.W_col := hW₀_sub hq₀_W₀
  have hsph_fix : ∀ α : ℝ, S.sphereFlow3 α w_pole = w_pole :=
    S.sphereFlow3_eq_self_of_sphereGen3_eq_zero (S.unitSphere3_sub_sphereShell3 hw_pole) hz_pole
  have hflow_fix : ∀ α : ℝ, S.spatialFlow3 α q₀ = q₀ := by
    intro α
    have hsh : w_pole ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw_pole
    have h1 := congr_arg spatialProj4 (S.Φ_col_horizonEmbed4 α hsh)
    rw [hsph_fix α, S.spatialProj4_horizonEmbed4] at h1
    have hp_col : S.horizonEmbed4 w_pole ∈ stationaryCylinder4 S.W_col :=
      S.horizonEmbed4_maps_collar hsh
    rw [S.spatialProj4_Φ_col α hp_col, S.spatialProj4_horizonEmbed4] at h1
    exact h1
  let v₀ : Vec3 := spatialProj4 (S.outwardNull4 w_pole)
  have hv₀_fix : ∀ α : ℝ, fderiv ℝ (S.spatialFlow3 α) q₀ v₀ = v₀ := by
    intro α
    have h := S.fderiv_spatialFlow3_outwardNull4 α hw_pole
    rw [hsph_fix α] at h
    exact h
  have hflow_diff : ∀ α : ℝ, ∀ q ∈ S.W_col, DifferentiableAt ℝ (S.spatialFlow3 α) q := by
    intro α q hq
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (S.spatialFlow3 α) S.W_col :=
      S.contDiffOn_spatialFlow3_vec.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy => ⟨trivial, hy⟩
    exact ((hcd.contDiffAt (S.W_col_open.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  -- Group-homomorphism properties of `A α := fderiv ℝ (S.spatialFlow3 α) q₀`
  have hA_comp : ∀ α β : ℝ,
      (fderiv ℝ (S.spatialFlow3 α) q₀).comp (fderiv ℝ (S.spatialFlow3 β) q₀) =
        fderiv ℝ (S.spatialFlow3 (α + β)) q₀ := by
    intro α β
    have hβ : HasFDerivAt (S.spatialFlow3 β) (fderiv ℝ (S.spatialFlow3 β) q₀) q₀ :=
      (hflow_diff β q₀ hq₀_col).hasFDerivAt
    have hα : HasFDerivAt (S.spatialFlow3 α) (fderiv ℝ (S.spatialFlow3 α) q₀)
        (S.spatialFlow3 β q₀) := by
      rw [hflow_fix β]; exact (hflow_diff α q₀ hq₀_col).hasFDerivAt
    have hcomp := hα.comp q₀ hβ
    have hev : (S.spatialFlow3 α ∘ S.spatialFlow3 β) =ᶠ[nhds q₀] S.spatialFlow3 (α + β) := by
      filter_upwards [S.W_col_open.mem_nhds hq₀_col] with q hq
      exact (S.spatialFlow3_add α β hq).symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique
      (hflow_diff (α + β) q₀ hq₀_col).hasFDerivAt
  have hA_zero : fderiv ℝ (S.spatialFlow3 0) q₀ = ContinuousLinearMap.id ℝ Vec3 := by
    have hev : S.spatialFlow3 0 =ᶠ[nhds q₀] id := by
      filter_upwards [S.W_col_open.mem_nhds hq₀_col] with q hq
      exact S.spatialFlow3_zero hq
    exact ((hasFDerivAt_id q₀).congr_of_eventuallyEq hev).fderiv
  have hA_neg_comp : ∀ α : ℝ,
      (fderiv ℝ (S.spatialFlow3 (-α)) q₀).comp (fderiv ℝ (S.spatialFlow3 α) q₀) =
        ContinuousLinearMap.id ℝ Vec3 := by
    intro α
    rw [hA_comp (-α) α, neg_add_cancel, hA_zero]
  have hA_per : ∀ α : ℝ,
      fderiv ℝ (S.spatialFlow3 (-(α + 2 * Real.pi))) q₀ =
        fderiv ℝ (S.spatialFlow3 (-α)) q₀ := by
    intro α
    have hev : S.spatialFlow3 (-(α + 2 * Real.pi)) =ᶠ[nhds q₀] S.spatialFlow3 (-α) := by
      filter_upwards [S.W_col_open.mem_nhds hq₀_col] with q hq
      have h1 : -(α + 2 * Real.pi) = ((-1 : ℤ) : ℝ) * (2 * Real.pi) + (-α) := by
        push_cast; ring
      rw [h1, S.spatialFlow3_int_mul_period hq (-1) (-α)]
    exact Filter.EventuallyEq.fderiv_eq hev
  -- Bochner integrand `F_i (α, q) = (fderiv (spatialFlow3 (-α)) q₀ (spatialFlow3 α q - q₀)) i`
  let F_int : Fin 3 → ℝ × Vec3 → ℝ := fun i p =>
    (fderiv ℝ (S.spatialFlow3 (-p.1)) q₀ (S.spatialFlow3 p.1 p.2 - q₀)) i
  have hF_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (F_int i) ((Set.univ : Set ℝ) ×ˢ S.W_col) := by
    intro i
    let U_prod : Set (ℝ × Vec3) := (Set.univ : Set ℝ) ×ˢ S.W_col
    have hUp_open : IsOpen U_prod := isOpen_univ.prod S.W_col_open
    have h_eq : ∀ p ∈ U_prod,
        F_int i p = ∑ j : Fin 3,
          (fderiv ℝ (fun r : ℝ × Vec3 => S.spatialFlow3 r.1 r.2 i) (-p.1, q₀)
            ((0 : ℝ), basisVec3 j)) *
          (S.spatialFlow3 p.1 p.2 j - q₀ j) := by
      rintro ⟨α, q⟩ ⟨_, hq⟩
      dsimp only [F_int]
      have hv_eq := vec3_eq_sum_basisVec3 (S.spatialFlow3 α q - q₀)
      conv_lhs => rw [hv_eq]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      -- Match partial derivative wrt `q` of `(r.1, r.2) ↦ S.spatialFlow3 r.1 r.2 i` at `(-α, q₀)`
      have hjoint_diff : DifferentiableAt ℝ
          (fun r : ℝ × Vec3 => S.spatialFlow3 r.1 r.2 i) (-α, q₀) :=
        (((S.contDiffOn_spatialFlow3 i).contDiffAt
          (hUp_open.mem_nhds ⟨trivial, hq₀_col⟩)).of_le (by simp)).differentiableAt one_ne_zero
      have hcoord_hd : HasFDerivAt (fun y : Vec3 => S.spatialFlow3 (-α) y i)
          ((coordCLM3 i).comp (fderiv ℝ (S.spatialFlow3 (-α)) q₀)) q₀ :=
        (coordCLM3 i).hasFDerivAt.comp q₀ (hflow_diff (-α) q₀ hq₀_col).hasFDerivAt
      have hin : HasFDerivAt (fun y : Vec3 => (-α, y))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) q₀ :=
        (hasFDerivAt_const (-α) q₀).prodMk (hasFDerivAt_id q₀)
      have h1 := (hjoint_diff.hasFDerivAt.comp q₀ hin).unique hcoord_hd
      have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 j)) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        coordCLM3, ContinuousLinearMap.proj_apply] at happ
      rw [happ, mul_comm]
    refine (ContDiffOn.sum fun j _ => ?_).congr h_eq
    have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun r : ℝ × Vec3 => S.spatialFlow3 r.1 r.2 i)) U_prod :=
      (S.contDiffOn_spatialFlow3 i).fderiv_of_isOpen hUp_open (by simp)
    have hin_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (-p.1, q₀)) U_prod :=
      contDiff_fst.neg.contDiffOn.prodMk contDiffOn_const
    have hin_maps : MapsTo (fun p : ℝ × Vec3 => (-p.1, q₀)) U_prod U_prod :=
      fun _ _ => ⟨trivial, hq₀_col⟩
    have hcoeff_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 =>
          fderiv ℝ (fun r : ℝ × Vec3 => S.spatialFlow3 r.1 r.2 i) (-p.1, q₀)
            ((0 : ℝ), basisVec3 j)) U_prod :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec3 j)).contDiff.comp_contDiffOn
        (hdf_cd.comp hin_cd hin_maps)
    exact hcoeff_cd.mul ((S.contDiffOn_spatialFlow3 j).sub contDiffOn_const)
  let B : Vec3 → Vec3 := fun q i =>
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int i (α, q)
  have hB_cd : ContDiffOn ℝ (⊤ : ℕ∞) B S.W_col :=
    contDiffOn_pi.mpr fun i =>
      contDiffOn_const.mul
        (contDiffOn_top_intervalIntegral_fin S.W_col_open (hF_cd i) 0 (2 * Real.pi))
  have hB_q₀ : B q₀ = 0 := by
    ext i
    dsimp only [B, F_int]
    have h0 : ∀ α : ℝ,
        (fderiv ℝ (S.spatialFlow3 (-α)) q₀ (S.spatialFlow3 α q₀ - q₀)) i = 0 := by
      intro α
      rw [hflow_fix α, sub_self, map_zero, Pi.zero_apply]
    simp_rw [h0]
    simp
  -- Compute `fderiv ℝ B q₀ = id`
  have hB_fderiv : fderiv ℝ B q₀ = ContinuousLinearMap.id ℝ Vec3 := by
    have hpi_hd : ∀ i : Fin 3, HasFDerivAt (fun q => B q i) (coordCLM3 i) q₀ := by
      intro i
      have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
      have hint_hd := hasFDerivAt_intervalIntegral_fin S.W_col_open
        ((hF_cd i).of_le h1_le) 0 (2 * Real.pi) hq₀_col
      have hsmul := hint_hd.const_mul (2 * Real.pi)⁻¹
      convert hsmul using 1
      ext v
      simp only [_root_.smul_apply, _root_.sum_apply,
        smul_eq_mul, coordCLM3, coordCLMFin, ContinuousLinearMap.proj_apply]
      -- Evaluate `fderiv ℝ (F_int i) (α, q₀) (0, basisVecFin 3 j) = (basisVec3 j) i`
      have heval : ∀ (α : ℝ) (j : Fin 3),
          fderiv ℝ (F_int i) (α, q₀) ((0 : ℝ), basisVecFin 3 j) =
            basisVecFin 3 j i := by
        intro α j
        have hslice : HasFDerivAt (fun q : Vec3 => F_int i (α, q))
            ((coordCLM3 i).comp ((fderiv ℝ (S.spatialFlow3 (-α)) q₀).comp
              (fderiv ℝ (S.spatialFlow3 α) q₀))) q₀ := by
          dsimp only [F_int]
          have hsub_hd : HasFDerivAt (fun q : Vec3 => S.spatialFlow3 α q - q₀)
              (fderiv ℝ (S.spatialFlow3 α) q₀) q₀ := by
            simpa using (hflow_diff α q₀ hq₀_col).hasFDerivAt.sub (hasFDerivAt_const q₀ q₀)
          exact (coordCLM3 i).hasFDerivAt.comp q₀
            ((fderiv ℝ (S.spatialFlow3 (-α)) q₀).hasFDerivAt.comp q₀ hsub_hd)
        rw [hA_neg_comp α, ContinuousLinearMap.comp_id] at hslice
        have hU_open : IsOpen ((Set.univ : Set ℝ) ×ˢ S.W_col) := isOpen_univ.prod S.W_col_open
        have hF_diff : DifferentiableAt ℝ (F_int i) (α, q₀) :=
          (((hF_cd i).contDiffAt (hU_open.mem_nhds ⟨trivial, hq₀_col⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin : HasFDerivAt (fun q : Vec3 => (α, q))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) q₀ :=
          (hasFDerivAt_const α q₀).prodMk (hasFDerivAt_id q₀)
        have h1 := (hF_diff.hasFDerivAt.comp q₀ hin).unique hslice
        have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVecFin 3 j)) h1
        simpa [ContinuousLinearMap.comp_apply, coordCLM3] using happ
      simp_rw [heval]
      have hP_ne : (2 * Real.pi) ≠ 0 := ne_of_gt (mul_pos two_pos Real.pi_pos)
      have hint_const : ∀ j : Fin 3,
          (∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), basisVecFin 3 j i) =
            (2 * Real.pi) * basisVecFin 3 j i := by
        intro j
        simp [intervalIntegral.integral_const, smul_eq_mul]
      simp_rw [hint_const]
      have hv_sum : v i = ∑ j : Fin 3, (basisVecFin 3 j i) * v j := by
        have h := congr_fun (vecFin_eq_sum_basisVecFin v) i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc (2 * Real.pi), ← mul_assoc (2 * Real.pi)⁻¹,
          inv_mul_cancel₀ hP_ne, one_mul]
    exact (hasFDerivAt_pi.mpr hpi_hd).fderiv
  -- `S¹`-equivariance `B (S.spatialFlow3 β q) = fderiv ℝ (S.spatialFlow3 β) q₀ (B q)`
  have hB_equiv : ∀ β : ℝ, ∀ q ∈ S.W_col,
      B (S.spatialFlow3 β q) = fderiv ℝ (S.spatialFlow3 β) q₀ (B q) := by
    intro β q hq
    ext i
    dsimp only [B]
    let Aβ : Vec3 →L[ℝ] Vec3 := fderiv ℝ (S.spatialFlow3 β) q₀
    have hF_shift : ∀ α : ℝ,
        F_int i (α, S.spatialFlow3 β q) =
          ∑ k : Fin 3, (Aβ (basisVec3 k) i) * F_int k (α + β, q) := by
      intro α
      dsimp only [F_int]
      rw [← S.spatialFlow3_add α β hq]
      have hchain : fderiv ℝ (S.spatialFlow3 (-α)) q₀ =
          Aβ.comp (fderiv ℝ (S.spatialFlow3 (-(α + β))) q₀) := by
        dsimp only [Aβ]
        rw [hA_comp β (-(α + β))]
        have harg : -α = β + -(α + β) := by ring
        rw [← harg]
      rw [hchain, ContinuousLinearMap.comp_apply]
      let w : Vec3 := fderiv ℝ (S.spatialFlow3 (-(α + β))) q₀
        (S.spatialFlow3 (α + β) q - q₀)
      change (Aβ w) i = ∑ k : Fin 3, (Aβ (basisVec3 k) i) * w k
      conv_lhs => rw [vec3_eq_sum_basisVec3 w]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hFk_cont : ∀ k : Fin 3, Continuous (fun α : ℝ => F_int k (α, q)) := by
      intro k
      exact (hF_cd k).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hq⟩
    have hFk_per : ∀ k : Fin 3,
        Function.Periodic (fun α : ℝ => F_int k (α, q)) (2 * Real.pi) := by
      intro k α
      dsimp only [F_int]
      have hper_q : S.spatialFlow3 (α + 2 * Real.pi) q = S.spatialFlow3 α q :=
        S.spatialFlow3_periodic hq α
      rw [hA_per α, hper_q]
    simp_rw [hF_shift]
    have hint_sum :
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          ∑ k : Fin 3, (Aβ (basisVec3 k) i) * F_int k (α + β, q)) =
        ∑ k : Fin 3, (Aβ (basisVec3 k) i) *
          (∫ α in (0 : ℝ)..(2 * Real.pi), F_int k (α, q)) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral_periodic_add (hFk_cont k) (hFk_per k) β]
      · intro k _
        exact (((hFk_cont k).comp (continuous_id.add continuous_const)).const_mul _).intervalIntegrable _ _
    rw [hint_sum, Finset.mul_sum]
    change ∑ k : Fin 3, (2 * Real.pi)⁻¹ * ((Aβ (basisVec3 k) i) *
        ∫ α in (0 : ℝ)..(2 * Real.pi), F_int k (α, q)) = (Aβ (B q)) i
    conv_rhs => rw [vec3_eq_sum_basisVec3 (B q)]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [B]
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  -- Local smooth inverse of `B` around `q₀ ∈ W₀`
  have hdet_B : ((fderiv ℝ B q₀ : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    rw [hB_fderiv]
    change (LinearMap.id : Vec3 →ₗ[ℝ] Vec3).det ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  obtain ⟨U', V', G, hU'_open, hq₀_U', hU'_sub, hV'_open, h0_V', hG_cd,
    _, hG_maps, hG_left, hG_right⟩ :=
    exists_smooth_local_inverse3 hW₀_open (hB_cd.mono hW₀_sub) hq₀_W₀ hdet_B
  rw [hB_q₀] at h0_V'
  have hG0 : G 0 = q₀ := by
    rw [← hB_q₀]; exact hG_left q₀ hq₀_U'
  -- Shrink `U'` to its `S¹`-invariant core `U_inv ⊆ U'`
  have ⟨hUinv_open, hUinv_sub, hUinv_flow⟩ :=
    S.isOpen_flowCore3 hU'_open (hU'_sub.trans hW₀_sub)
  let U_inv := {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ U'}
  have hq₀_Uinv : q₀ ∈ U_inv :=
    ⟨hq₀_col, fun α _ => by rw [hflow_fix α]; exact hq₀_U'⟩
  -- Compute `fderiv ℝ G 0 = id`
  have hG_diff0 : DifferentiableAt ℝ G 0 :=
    ((hG_cd.contDiffAt (hV'_open.mem_nhds h0_V')).of_le (by simp)).differentiableAt one_ne_zero
  have hB_diff0 : DifferentiableAt ℝ B q₀ :=
    ((hB_cd.contDiffAt (S.W_col_open.mem_nhds hq₀_col)).of_le (by simp)).differentiableAt one_ne_zero
  have hG_fderiv0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ Vec3 := by
    have hB_at : HasFDerivAt B (ContinuousLinearMap.id ℝ Vec3) (G 0) := by
      rw [hG0, ← hB_fderiv]; exact hB_diff0.hasFDerivAt
    have hcomp := hB_at.comp (0 : Vec3) hG_diff0.hasFDerivAt
    have hev : (B ∘ G) =ᶠ[nhds (0 : Vec3)] id := by
      filter_upwards [hV'_open.mem_nhds h0_V'] with y hy
      exact hG_right y hy
    have hid := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (0 : Vec3))
    simpa [ContinuousLinearMap.id_comp] using hid
  -- Ray `γ_ax s := G (s • v₀)` enters `U_inv ∩ S.Q` for small `s > 0`
  let ρ₃ : Vec3 → ℝ := fun q => (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv q) - 1)
  have hq₀_Ω : q₀ ∈ S.Ω₃ := S.W_col_sub hq₀_col
  have hρ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₃ S.Ω₃ :=
    contDiffOn_const.mul
      ((contDiff_euclidNormSq3.comp_contDiffOn S.contDiffOn_Ψ₃_inv).sub contDiffOn_const)
  have hρ₃_diff : DifferentiableAt ℝ ρ₃ q₀ :=
    ((hρ₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq₀_Ω)).of_le (by simp)).differentiableAt one_ne_zero
  have hγ_hd : HasDerivAt (fun s : ℝ => G (s • v₀)) v₀ 0 := by
    have hlin : HasDerivAt (fun s : ℝ => s • v₀) v₀ 0 :=
      hasDerivAt_vec3_of_coords fun i => by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (v₀ i)
    have hGat : HasFDerivAt G (ContinuousLinearMap.id ℝ Vec3) ((0 : ℝ) • v₀) := by
      rw [zero_smul, ← hG_fderiv0]; exact hG_diff0.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := G) (f := fun s : ℝ => s • v₀) hGat hlin
    exact hasDerivAt_vec3_of_coords fun i => by
      have hi : HasDerivAt ((coordCLM3 i) ∘ (G ∘ fun s : ℝ => s • v₀)) (v₀ i) 0 :=
        (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hcomp
      exact hi
  have hρ_γ_hd : HasDerivAt (fun s : ℝ => ρ₃ (G (s • v₀)))
      (dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w_pole) (S.outwardNull4 w_pole)) 0 := by
    have hρ_at : HasFDerivAt ρ₃ (fderiv ℝ ρ₃ q₀) (G ((0 : ℝ) • v₀)) := by
      rw [zero_smul, hG0]; exact hρ₃_diff.hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt 0 (l := ρ₃) (f := fun s : ℝ => G (s • v₀)) hρ_at hγ_hd
    let p := S.horizonEmbed4 w_pole
    have hsp_p : spatialProj4 p = q₀ := S.spatialProj4_horizonEmbed4 w_pole
    have hd_comp : HasFDerivAt (fun x : Vec4 => ρ₃ (spatialProj4 x))
        ((fderiv ℝ ρ₃ q₀).comp (fderiv ℝ spatialProj4 p)) p := by
      have ha : HasFDerivAt ρ₃ (fderiv ℝ ρ₃ q₀) (spatialProj4 p) := by
        rw [hsp_p]; exact hρ₃_diff.hasFDerivAt
      exact ha.comp p (contDiff_spatialProj4.differentiable (by simp) p).hasFDerivAt
    have hdef_eq : (fun x : Vec4 => ρ₃ (spatialProj4 x)) = S.horizonDef4 := rfl
    rw [hdef_eq] at hd_comp
    have hsp_lin : fderiv ℝ spatialProj4 p (S.outwardNull4 w_pole) = v₀ := by
      let Lsp : Vec4 →L[ℝ] Vec3 :=
        ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
      have hL : HasFDerivAt spatialProj4 Lsp p :=
        hasFDerivAt_pi.mpr fun i => hasFDerivAt_coord4 i.succ p
      rw [hL.fderiv]; rfl
    have heq_dd : fderiv ℝ ρ₃ q₀ v₀ =
        dirDeriv4 S.horizonDef4 p (S.outwardNull4 w_pole) := by
      unfold dirDeriv4
      rw [← fderiv_apply_eq_sum_pderiv4, hd_comp.fderiv,
          ContinuousLinearMap.comp_apply, hsp_lin]
    rw [heq_dd] at h1
    exact h1
  have hρ0 : ρ₃ (G ((0 : ℝ) • v₀)) = 0 := by
    rw [zero_smul, hG0]
    dsimp only [ρ₃, q₀]
    rw [S.Ψ₃_left_inv w_pole (S.unitSphere3_sub_exteriorBall3_r_in hw_pole)]
    have hw1 : euclidNormSq3 w_pole = 1 := hw_pole
    linarith
  have hd_pos : 0 < dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w_pole) (S.outwardNull4 w_pole) :=
    S.dirDeriv4_horizonDef4_outwardNull4_pos hw_pole
  -- From `HasDerivAt` with positive derivative at `0`, `ρ₃ (G (s • v₀)) > 0` for small `s > 0`
  have hev_pos : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ρ₃ (G (s • v₀)) := by
    have hslope := hρ_γ_hd.tendsto_slope_zero_right
    have hev_sl := hslope (lt_mem_nhds (half_lt_self hd_pos))
    filter_upwards [hev_sl, self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
    have hsl : dirDeriv4 S.horizonDef4 (S.horizonEmbed4 w_pole) (S.outwardNull4 w_pole) / 2 <
        s⁻¹ * (ρ₃ (G (s • v₀)) - ρ₃ (G ((0 : ℝ) • v₀))) := by
      simpa [zero_add, smul_eq_mul] using hs
    rw [hρ0, sub_zero] at hsl
    have hmul := mul_lt_mul_of_pos_left hsl hs_pos
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs_pos), one_mul] at hmul
    nlinarith
  have hev_V' : ∀ᶠ s : ℝ in nhds 0, s • v₀ ∈ V' := by
    have hc : Continuous (fun s : ℝ => s • v₀) := continuous_id.smul continuous_const
    have h0 : (0 : ℝ) • v₀ ∈ V' := by simpa using h0_V'
    exact hc.continuousAt (hV'_open.mem_nhds h0)
  have hev_Uinv : ∀ᶠ s : ℝ in nhds 0, G (s • v₀) ∈ U_inv := by
    have hc : ContinuousAt (fun s : ℝ => G (s • v₀)) 0 := hγ_hd.continuousAt
    have h0 : G ((0 : ℝ) • v₀) ∈ U_inv := by rw [zero_smul, hG0]; exact hq₀_Uinv
    exact hc (hUinv_open.mem_nhds h0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp (hev_V'.and hev_Uinv)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_pos)
  let δ_ax : ℝ := min δ₁ δ₂
  have hδ_ax_pos : 0 < δ_ax := lt_min hδ₁_pos hδ₂_pos
  let γ_ax : ℝ → Vec3 := fun s => G (s • v₀)
  have hγ_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ_ax (Metric.ball 0 δ_ax) :=
    hG_cd.comp (contDiff_id.smul contDiff_const).contDiffOn fun s hs =>
      (hδ₁_sub (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))).1
  have hγ_0 : γ_ax 0 = S.Ψ₃ w_pole := by
    dsimp only [γ_ax]
    rw [zero_smul, hG0]
  refine ⟨δ_ax, γ_ax, hδ_ax_pos, hγ_cd, hγ_0, hγ_hd, ?_, ?_⟩
  · intro s₀ hs₀
    have hs₀_lt₁ : dist s₀ 0 < δ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hs₀) (min_le_left _ _)
    obtain ⟨hs₀_V', hs₀_Uinv⟩ := hδ₁_sub hs₀_lt₁
    let q_ax : Vec3 := γ_ax s₀
    have hq_ax_U' : q_ax ∈ U' := hUinv_sub hs₀_Uinv
    have hq_ax_W₀ : q_ax ∈ W₀ := hU'_sub hq_ax_U'
    have hq_ax_col : q_ax ∈ S.W_col := hW₀_sub hq_ax_W₀
    have hq_ax_fix : ∀ β : ℝ, S.spatialFlow3 β q_ax = q_ax := by
      intro β
      have hβ_Uinv : S.spatialFlow3 β q_ax ∈ U_inv := hUinv_flow β q_ax hs₀_Uinv
      have hβ_U' : S.spatialFlow3 β q_ax ∈ U' := hUinv_sub hβ_Uinv
      have hB_ax : B q_ax = s₀ • v₀ := hG_right (s₀ • v₀) hs₀_V'
      have hB_β : B (S.spatialFlow3 β q_ax) = B q_ax := by
        rw [hB_equiv β q_ax hq_ax_col, hB_ax, map_smul, hv₀_fix β]
      calc
        S.spatialFlow3 β q_ax = G (B (S.spatialFlow3 β q_ax)) := (hG_left _ hβ_U').symm
        _ = G (B q_ax) := by rw [hB_β]
        _ = q_ax := hG_left q_ax hq_ax_U'
    refine ⟨hq_ax_W₀, ?_⟩
    have hpt_col : spacetimePoint4 0 q_ax ∈ stationaryCylinder4 S.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 S.W_col 0 q_ax).mpr hq_ax_col
    ext μ
    rw [Pi.zero_apply, ← S.periodic_collar_flow.flow_generator _ hpt_col μ]
    cases μ using Fin.cases with
    | zero =>
      let τ : ℝ → ℝ := fun β => S.flowTimeCocycle3 β q_ax
      have hτ_eq : (fun β : ℝ => S.Φ_col β (spacetimePoint4 0 q_ax) 0) = τ := rfl
      rw [hτ_eq]
      have hτ_add : ∀ β γ : ℝ, τ (β + γ) = τ β + τ γ := by
        intro β γ
        dsimp only [τ]
        rw [S.flowTimeCocycle3_add β γ hq_ax_col, hq_ax_fix γ]
      have hτ0 : τ 0 = 0 := by
        have h := hτ_add 0 0
        rw [add_zero] at h; linarith
      have hτ_2pi : τ (2 * Real.pi) = 0 := S.flowTimeCocycle3_period hq_ax_col
      have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ := by
        rw [← contDiffOn_univ]
        exact S.contDiffOn_flowTimeCocycle3.comp
          (contDiff_id.contDiffOn.prodMk contDiffOn_const) fun β _ => ⟨trivial, hq_ax_col⟩
      have hτ_diff : ∀ γ : ℝ, DifferentiableAt ℝ τ γ :=
        fun γ => hτ_cd.differentiable (by simp) γ
      let c₀ : ℝ := deriv τ 0
      have hτ_deriv_const : ∀ γ : ℝ, HasDerivAt τ c₀ γ := by
        intro γ
        have hshift : HasDerivAt (fun s : ℝ => τ (s + γ)) c₀ 0 := by
          have h_eq : (fun s : ℝ => τ (s + γ)) = fun s : ℝ => τ s + τ γ :=
            funext fun s => hτ_add s γ
          rw [h_eq]
          exact (hτ_diff 0).hasDerivAt.add_const (τ γ)
        have hin : HasDerivAt (fun s : ℝ => s + γ) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).add_const γ
        have hat : HasDerivAt τ (deriv τ γ) ((0 : ℝ) + γ) := by
          rw [zero_add]; exact (hτ_diff γ).hasDerivAt
        have hcomp := hat.comp 0 hin
        rw [mul_one] at hcomp
        have hce : deriv τ γ = c₀ := hcomp.unique hshift
        rw [← hce]
        exact (hτ_diff γ).hasDerivAt
      have hlin_zero : ∀ γ : ℝ, HasDerivAt (fun s : ℝ => τ s - c₀ * s) 0 γ := by
        intro γ
        have h1 : HasDerivAt (fun s : ℝ => c₀ * s) c₀ γ := by
          simpa using (hasDerivAt_id' γ).const_mul c₀
        simpa only [sub_self] using (hτ_deriv_const γ).fun_sub h1
      have hconst_fn : τ (2 * Real.pi) - c₀ * (2 * Real.pi) = τ 0 - c₀ * 0 :=
        is_const_of_deriv_eq_zero (fun γ => (hlin_zero γ).differentiableAt)
          (fun γ => (hlin_zero γ).deriv) (2 * Real.pi) 0
      rw [hτ_2pi, hτ0, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hconst_fn
      exact (mul_eq_zero.mp hconst_fn).resolve_right (ne_of_gt (mul_pos two_pos Real.pi_pos))
    | succ i =>
      have h_const : (fun β : ℝ => S.Φ_col β (spacetimePoint4 0 q_ax) i.succ) =
          fun _ : ℝ => q_ax i := by
        ext β
        exact congr_fun (hq_ax_fix β) i
      rw [h_const, deriv_const]
  · intro s₀ hs₀
    have hs₀_dist : dist s₀ 0 < δ_ax := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀.1]
      exact hs₀.2
    obtain ⟨_, hs₀_Uinv⟩ := hδ₁_sub (lt_of_lt_of_le hs₀_dist (min_le_left _ _))
    have hs₀_ρ : 0 < ρ₃ (γ_ax s₀) :=
      hδ₂_sub (lt_of_lt_of_le hs₀_dist (min_le_right _ _)) hs₀.1
    have hq_ax_col : γ_ax s₀ ∈ S.W_col := hW₀_sub (hU'_sub (hUinv_sub hs₀_Uinv))
    rw [S.mem_Q_iff]
    refine ⟨S.W_col_sub hq_ax_col, ?_⟩
    change (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv (γ_ax s₀))
    dsimp only [ρ₃, γ_ax] at hs₀_ρ ⊢
    linarith

/-- At any horizon fixed point `w_pole ∈ unitSphere3` of `S.sphereFlow3` (`S.sphereGen3 w_pole = 0`)
and inside any open neighborhood `W₀ ⊆ S.W_col` of `S.Ψ₃ w_pole`, Bochner `S¹`-linearization of
`S.spatialFlow3` produces an exterior symmetry-axis point `q_ax ∈ W₀ ∩ S.Q` where `S.Z_col`
vanishes (`S.Z_col (spacetimePoint4 0 q_ax) = 0`). -/
theorem exists_axis_point_in_collar (S : RotatingDegenerateVacuumExterior4)
    {w_pole : Vec3} (hw_pole : w_pole ∈ unitSphere3)
    (hz_pole : S.sphereGen3 w_pole = 0)
    {W₀ : Set Vec3} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ S.W_col)
    (hq₀_W₀ : S.Ψ₃ w_pole ∈ W₀) :
    ∃ q_ax ∈ W₀ ∩ S.Q, S.Z_col (spacetimePoint4 0 q_ax) = 0 := by
  obtain ⟨δ_ax, γ_ax, hδ_pos, _, _, _, hball, hQ⟩ :=
    S.exists_axis_curve_in_collar hw_pole hz_pole hW₀_open hW₀_sub hq₀_W₀
  have hmem_ball : δ_ax / 2 ∈ Metric.ball (0 : ℝ) δ_ax := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hmem_Ioo : δ_ax / 2 ∈ Set.Ioo (0 : ℝ) δ_ax :=
    ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  exact ⟨γ_ax (δ_ax / 2), ⟨(hball _ hmem_ball).1, hQ _ hmem_Ioo⟩, (hball _ hmem_ball).2⟩

/-! ### 5. `S¹`-averaged NHEK collar function with compact absolute-value sublevels and exact horizon radial jet -/

/-- Constructs an `S¹`-invariant open horizon collar `W_inv ⊆ W_tub` and the `S¹`-averaged smooth
NHEK-adapted collar function `σ_3 : Vec3 → ℝ` on `W_inv` with compact and closed absolute-value
sublevel sets `{q ∈ W_inv | |σ_3 q| ≤ c}` for `0 ≤ c ≤ 2 * δ₀`, exact sign
characterization of `S.Q` and `S.horizonSection3`, and exact first radial derivative
`1 / (1 + y_S(w)²)` along `S.outwardNull4 w` on `unitSphere3`. -/
theorem exists_averaged_collar_function (S : RotatingDegenerateVacuumExterior4)
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_open : IsOpen W_tub) (hW_sub : W_tub ⊆ S.W_col)
    (_hH_sub : S.horizonSection3 ⊆ W_tub)
    (hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv W_tub)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hmaps_inv : MapsTo Ξ_inv W_tub (tubShell3 r_tub))
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (_hright : ∀ q ∈ W_tub, S.collarTubularMap3 (Ξ_inv q) = q)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    (hH_iff : ∀ q ∈ W_tub, q ∈ S.horizonSection3 ↔ euclidNorm3 (Ξ_inv q) = 1)
    {y_S : Vec3 → ℝ}
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hy_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, y_S (S.sphereFlow3 α w) = y_S w) :
    ∃ (W_inv : Set Vec3) (σ_3 : Vec3 → ℝ) (δ₀ : ℝ),
      0 < δ₀ ∧
      IsOpen W_inv ∧ W_inv ⊆ W_tub ∧ S.horizonSection3 ⊆ W_inv ∧
      (∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv ∧
      (∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q) ∧
      (∀ q ∈ W_inv, q ∈ S.Q ↔ 0 < σ_3 q) ∧
      (∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ₀ →
        IsCompact {q ∈ W_inv | |σ_3 q| ≤ c} ∧
        IsClosed {q ∈ W_inv | |σ_3 q| ≤ c}) ∧
      (∀ w ∈ unitSphere3,
        fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) =
          1 / (1 + (y_S w) ^ 2)) := by
  -- Step 1: `S¹`-invariant core `W_core ⊆ W_tub` containing `S.horizonSection3`
  have ⟨hWc_open, hWc_sub, hWc_flow⟩ := S.isOpen_flowCore3 hW_open hW_sub
  let W_core : Set Vec3 :=
    {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ W_tub}
  have hH_sub_Wc : S.horizonSection3 ⊆ W_core := by
    intro q hq
    exact ⟨S.horizon_sub_collar hq, fun α _ => hWc_sub |> fun _ =>
      _hH_sub (S.spatialFlow3_preserves_horizon α hq)⟩
  -- Define raw & `S¹`-averaged collar function on `W_core`
  have hSh_half : tubShell3 r_tub ⊆ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hrt_le.trans (by norm_num))
  let σ_raw : Vec3 → ℝ := fun q =>
    (euclidNorm3 (Ξ_inv q) - 1) / (1 + (y_S (radialProj3 (Ξ_inv q))) ^ 2)
  have hσ_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_raw W_tub := by
    have hinv_half : MapsTo Ξ_inv W_tub (exteriorBall3 (1 / 2 : ℝ)) :=
      hmaps_inv.mono_right hSh_half
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => euclidNorm3 (Ξ_inv q) - 1) W_tub :=
      (contDiffOn_euclidNorm3.comp hinv_cd hinv_half).sub contDiffOn_const
    have hrad_maps : MapsTo (fun q => radialProj3 (Ξ_inv q)) W_tub (exteriorBall3 (1 / 2 : ℝ)) := by
      intro q hq
      have hw : radialProj3 (Ξ_inv q) ∈ unitSphere3 :=
        radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 (hinv_half hq))
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (radialProj3 (Ξ_inv q))
      have hw1 : euclidNormSq3 (radialProj3 (Ξ_inv q)) = 1 := hw
      rw [hw1]; norm_num
    have hy_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => y_S (radialProj3 (Ξ_inv q))) W_tub :=
      hy_cd.comp (contDiffOn_radialProj3.comp hinv_cd hinv_half) hrad_maps
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => 1 + (y_S (radialProj3 (Ξ_inv q))) ^ 2) W_tub :=
      contDiffOn_const.add (hy_comp.pow 2)
    exact hnum.div hden fun q _ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  let F_σ : ℝ × Vec3 → ℝ := fun p => σ_raw (S.spatialFlow3 p.1 p.2)
  have hF_σ_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_σ ((Set.univ : Set ℝ) ×ˢ W_core) := by
    have hflow_sub : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2) ((Set.univ : Set ℝ) ×ˢ W_core) :=
      S.contDiffOn_spatialFlow3_vec.mono (Set.prod_mono_right (hWc_sub.trans hW_sub))
    have hflow_maps : MapsTo (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
        ((Set.univ : Set ℝ) ×ˢ W_core) W_tub :=
      fun p hp => hWc_sub (hWc_flow p.1 p.2 hp.2)
    change ContDiffOn ℝ (⊤ : ℕ∞) (σ_raw ∘ fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ W_core)
    exact hσ_raw_cd.comp hflow_sub hflow_maps
  have hg_cont_of : ∀ q ∈ W_core, Continuous (fun α : ℝ => σ_raw (S.spatialFlow3 α q)) := by
    intro q hq
    change Continuous (F_σ ∘ fun α : ℝ => (α, q))
    exact hF_σ_cd.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hq⟩
  let σ_3 : Vec3 → ℝ := fun q =>
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q)
  have hσ_3_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_core :=
    contDiffOn_const.mul
      (contDiffOn_top_intervalIntegral_fin hWc_open hF_σ_cd 0 (2 * Real.pi))
  have hσ_3_flow : ∀ β : ℝ, ∀ q ∈ W_core, σ_3 (S.spatialFlow3 β q) = σ_3 q := by
    intro β q hq
    have hq_col : q ∈ S.W_col := hW_sub (hWc_sub hq)
    dsimp only [σ_3]
    congr 1
    have hshift : (fun α : ℝ => σ_raw (S.spatialFlow3 α (S.spatialFlow3 β q))) =
        fun α : ℝ => σ_raw (S.spatialFlow3 (α + β) q) := by
      ext α; rw [S.spatialFlow3_add α β hq_col]
    rw [hshift]
    have hg_cont : Continuous (fun α : ℝ => σ_raw (S.spatialFlow3 α q)) := hg_cont_of q hq
    have hg_per : Function.Periodic (fun α : ℝ => σ_raw (S.spatialFlow3 α q)) (2 * Real.pi) := by
      intro α
      change σ_raw (S.spatialFlow3 (α + 2 * Real.pi) q) = σ_raw (S.spatialFlow3 α q)
      have hper_q : S.spatialFlow3 (α + 2 * Real.pi) q = S.spatialFlow3 α q :=
        S.spatialFlow3_periodic hq_col α
      rw [hper_q]
    exact intervalIntegral_periodic_add hg_cont hg_per β
  -- Sign of `σ_raw` on `W_tub` and `σ_3` on `W_core`
  have hσ_raw_pos : ∀ q ∈ W_tub, q ∈ S.Q → 0 < σ_raw q := by
    intro q hq hqQ
    dsimp only [σ_raw]
    exact div_pos (sub_pos.mpr ((hQ_iff q hq).mp hqQ))
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hσ_raw_zero : ∀ q ∈ W_tub, q ∈ S.horizonSection3 → σ_raw q = 0 := by
    intro q hq hqH
    dsimp only [σ_raw]
    rw [(hH_iff q hq).mp hqH, sub_self, zero_div]
  have hσ_raw_neg : ∀ q ∈ W_tub, euclidNormSq3 (S.Ψ₃_inv q) < 1 → σ_raw q < 0 := by
    intro q hq hlt
    have hnotQ : q ∉ S.Q := by
      intro hqQ
      have hgt : (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) := ((S.mem_Q_iff q).mp hqQ).2
      linarith
    have hnotH : q ∉ S.horizonSection3 := by
      rintro ⟨w, hw, rfl⟩
      rw [S.Ψ₃_left_inv w (S.unitSphere3_sub_exteriorBall3_r_in hw)] at hlt
      have hw1 : euclidNormSq3 w = 1 := hw
      linarith
    have hle1 : euclidNorm3 (Ξ_inv q) ≤ 1 := not_lt.mp (mt (hQ_iff q hq).mpr hnotQ)
    have hne1 : euclidNorm3 (Ξ_inv q) ≠ 1 := mt (hH_iff q hq).mpr hnotH
    have hlt1 : euclidNorm3 (Ξ_inv q) < 1 := lt_of_le_of_ne hle1 hne1
    dsimp only [σ_raw]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt1)
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hP_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hσ_3_Q : ∀ q ∈ W_core, q ∈ S.Q ↔ 0 < σ_3 q := by
    intro q hq
    have hq_col : q ∈ S.W_col := hW_sub (hWc_sub hq)
    have hg_cont : Continuous (fun α : ℝ => σ_raw (S.spatialFlow3 α q)) := hg_cont_of q hq
    constructor
    · intro hqQ
      have hpos_all : ∀ α : ℝ, 0 < σ_raw (S.spatialFlow3 α q) := fun α =>
        hσ_raw_pos _ (hWc_sub (hWc_flow α q hq))
          (S.spatialFlow3_preserves_Q_inter_collar α hq_col hqQ)
      -- Continuous positive function on `[0, 2π]` has positive minimum `m > 0`
      obtain ⟨α_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (le_of_lt hP_pos)) hg_cont.continuousOn
      have hm_pos : 0 < σ_raw (S.spatialFlow3 α_min q) := hpos_all α_min
      have hint_ge :
          (∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α_min q)) ≤
            ∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q) :=
        intervalIntegral.integral_mono_on (le_of_lt hP_pos)
          (intervalIntegrable_const) (hg_cont.intervalIntegrable _ _)
          (fun α hα => hmin hα)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      have hint_pos : 0 < ∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q) :=
        lt_of_lt_of_le (mul_pos hP_pos hm_pos) hint_ge
      exact mul_pos (inv_pos.mpr hP_pos) hint_pos
    · intro hpos
      by_contra hnotQ
      have hq_Ω : q ∈ S.Ω₃ := S.W_col_sub hq_col
      have hle1 : euclidNormSq3 (S.Ψ₃_inv q) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact hnotQ ((S.mem_Q_iff q).mpr ⟨hq_Ω,
          show (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) by linarith⟩)
      rcases eq_or_lt_of_le hle1 with heq1 | hlt1
      · have hqH : q ∈ S.horizonSection3 :=
          ⟨S.Ψ₃_inv q, heq1, S.Ψ₃_right_inv q hq_Ω⟩
        have hz_all : ∀ α : ℝ, σ_raw (S.spatialFlow3 α q) = 0 := fun α =>
          hσ_raw_zero _ (hWc_sub (hWc_flow α q hq)) (S.spatialFlow3_preserves_horizon α hqH)
        have h0 : σ_3 q = 0 := by dsimp only [σ_3]; simp_rw [hz_all]; simp
        linarith
      · have hneg_all : ∀ α : ℝ, σ_raw (S.spatialFlow3 α q) ≤ 0 := fun α =>
          le_of_lt (hσ_raw_neg _ (hWc_sub (hWc_flow α q hq))
            (S.spatialFlow3_preserves_lt_one α hq_col hlt1))
        have hint_le :
            (∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q)) ≤
              ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
          intervalIntegral.integral_mono_on (le_of_lt hP_pos)
            (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
            (fun α _ => hneg_all α)
        simp only [intervalIntegral.integral_zero] at hint_le
        have hle0 : σ_3 q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hP_pos)) hint_le
        linarith
  have hσ_3_H : ∀ q ∈ W_core, q ∈ S.horizonSection3 ↔ σ_3 q = 0 := by
    intro q hq
    have hq_col : q ∈ S.W_col := hW_sub (hWc_sub hq)
    have hq_Ω : q ∈ S.Ω₃ := S.W_col_sub hq_col
    constructor
    · intro hqH
      have hz_all : ∀ α : ℝ, σ_raw (S.spatialFlow3 α q) = 0 := fun α =>
        hσ_raw_zero _ (hWc_sub (hWc_flow α q hq)) (S.spatialFlow3_preserves_horizon α hqH)
      dsimp only [σ_3]; simp_rw [hz_all]; simp
    · intro h0
      have hnotQ : q ∉ S.Q := by
        intro hqQ
        have hp := (hσ_3_Q q hq).mp hqQ
        linarith
      have hle1 : euclidNormSq3 (S.Ψ₃_inv q) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact hnotQ ((S.mem_Q_iff q).mpr ⟨hq_Ω,
          show (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) by linarith⟩)
      rcases eq_or_lt_of_le hle1 with heq1 | hlt1
      · exact ⟨S.Ψ₃_inv q, heq1, S.Ψ₃_right_inv q hq_Ω⟩
      · have hg_cont : Continuous (fun α : ℝ => σ_raw (S.spatialFlow3 α q)) := hg_cont_of q hq
        obtain ⟨α_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (le_of_lt hP_pos)) hg_cont.continuousOn
        have hM_neg : σ_raw (S.spatialFlow3 α_max q) < 0 :=
          hσ_raw_neg _ (hWc_sub (hWc_flow α_max q hq))
            (S.spatialFlow3_preserves_lt_one α_max hq_col hlt1)
        have hint_le :
            (∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q)) ≤
              ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α_max q) :=
          intervalIntegral.integral_mono_on (le_of_lt hP_pos)
            (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
            (fun α hα => hmax hα)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
        have hint_neg : (∫ α in (0 : ℝ)..(2 * Real.pi), σ_raw (S.spatialFlow3 α q)) < 0 :=
          lt_of_le_of_lt hint_le (mul_neg_of_pos_of_neg hP_pos hM_neg)
        have hneg : σ_3 q < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hP_pos) hint_neg
        linarith
  -- Step 2: find `r_1 ∈ (0, r_tub / 2]` with `Ξ '' {|‖u‖ - 1| ≤ r_1} ⊆ W_core`
  have hex_r1 : ∃ r_1 : ℝ, 0 < r_1 ∧ r_1 ≤ r_tub / 2 ∧
      (S.collarTubularMap3 '' {u : Vec3 | |euclidNorm3 u - 1| ≤ r_1}) ⊆ W_core := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ (r_tub / 2) / ((n : ℝ) + 1) ∧
        S.collarTubularMap3 u ∉ W_core := by
      intro n
      have hp : 0 < (r_tub / 2) / ((n : ℝ) + 1) := div_pos (half_pos hrt_pos) (by positivity)
      have hl : (r_tub / 2) / ((n : ℝ) + 1) ≤ r_tub / 2 :=
        div_le_self (le_of_lt (half_pos hrt_pos))
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
      obtain ⟨_, ⟨u, hu, rfl⟩, hnot⟩ := Set.not_subset.mp (hno _ hp hl)
      exact ⟨u, hu, hnot⟩
    choose u hu hnot using hseq
    have hK : IsCompact {v : Vec3 | |euclidNorm3 v - 1| ≤ r_tub / 2} :=
      isCompact_closedTubShell3 (by linarith)
    have hu_K : ∀ n : ℕ, u n ∈ {v : Vec3 | |euclidNorm3 v - 1| ≤ r_tub / 2} := fun n =>
      (hu n).trans (div_le_self (le_of_lt (half_pos hrt_pos))
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]))
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hu_K
    have hnorm_cont : Continuous (fun v : Vec3 => |euclidNorm3 v - 1|) :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs
    have hzero_lim : Tendsto (fun n : ℕ => (r_tub / 2) / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := r_tub / 2)).div_atTop (h1.comp hφ_mono.tendsto_atTop)
    have hw_sph : w ∈ unitSphere3 := by
      have hle0 : |euclidNorm3 w - 1| ≤ 0 :=
        le_of_tendsto_of_tendsto ((hnorm_cont.tendsto w).comp hφ_lim) hzero_lim
          (Eventually.of_forall fun n => hu (φ n))
      have heq1 : euclidNorm3 w = 1 := by
        linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
      change euclidNormSq3 w = 1
      rw [← sq_euclidNorm3 w, heq1]; norm_num
    have hw_uh : w ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have hw1 : euclidNormSq3 w = 1 := hw_sph
      rw [hw1]; norm_num
    have hΞ_lim : Tendsto (fun n => S.collarTubularMap3 (u (φ n))) atTop
        (nhds (S.collarTubularMap3 w)) :=
      (S.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hw_uh)).tendsto.comp hφ_lim
    have hw_Wc : S.collarTubularMap3 w ∈ W_core := by
      rw [S.collarTubularMap3_on_unitSphere3 hw_sph]
      exact hH_sub_Wc ⟨w, hw_sph, rfl⟩
    obtain ⟨n, hn⟩ := (hΞ_lim.eventually (hWc_open.mem_nhds hw_Wc)).exists
    exact hnot (φ n) hn
  obtain ⟨r_1, hr1_pos, hr1_le, hK1_sub_Wc⟩ := hex_r1
  have hr1_lt_tub : r_1 < r_tub := by linarith
  -- Open sub-tubular neighborhood `W_tub₁ := Ξ '' tubShell3 r_1` and its `S¹`-core `W_inv`
  let W_tub₁ : Set Vec3 := S.collarTubularMap3 '' tubShell3 r_1
  have hWt1_sub_K1 : W_tub₁ ⊆ S.collarTubularMap3 '' {u : Vec3 | |euclidNorm3 u - 1| ≤ r_1} :=
    Set.image_mono fun _ (hu : |euclidNorm3 _ - 1| < r_1) => le_of_lt hu
  have hWt1_sub_W : W_tub₁ ⊆ W_tub := fun q ⟨u, (hu : |euclidNorm3 u - 1| < r_1), hqu⟩ => by
    rw [← hqu]; exact hmaps_fwd (lt_trans hu hr1_lt_tub)
  have hWt1_eq : W_tub₁ = {q ∈ W_tub | Ξ_inv q ∈ tubShell3 r_1} := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨u, (hu : |euclidNorm3 u - 1| < r_1), rfl⟩
      have hu_tub : u ∈ tubShell3 r_tub := lt_trans hu hr1_lt_tub
      refine ⟨hmaps_fwd hu_tub, ?_⟩
      rw [hleft u hu_tub]; exact hu
    · rintro ⟨hq_W, hinv_mem⟩
      exact ⟨Ξ_inv q, hinv_mem, _hright q hq_W⟩
  have hWt1_open : IsOpen W_tub₁ := by
    rw [hWt1_eq]
    exact hinv_cd.continuousOn.isOpen_inter_preimage hW_open (isOpen_tubShell3 r_1)
  have ⟨hWinv_open, hWinv_sub_Wt1, hWinv_flow⟩ :=
    S.isOpen_flowCore3 hWt1_open (hWt1_sub_W.trans hW_sub)
  let W_inv : Set Vec3 :=
    {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ W_tub₁}
  have hWinv_sub_Wc : W_inv ⊆ W_core :=
    (hWinv_sub_Wt1.trans hWt1_sub_K1).trans hK1_sub_Wc
  have hH_sub_Winv : S.horizonSection3 ⊆ W_inv := by
    intro q hq
    refine ⟨S.horizon_sub_collar hq, fun α _ => ?_⟩
    rcases S.spatialFlow3_preserves_horizon α hq with ⟨w, hw, hqw⟩
    exact ⟨w, unitSphere3_sub_tubShell3 hr1_pos hw,
      by rw [S.collarTubularMap3_on_unitSphere3 hw, hqw]⟩
  -- Compact boundary `B_1 := Ξ '' {|‖u‖ - 1| = r_1} ⊆ K_1 ⊆ W_core` where `|σ_3| ≥ m_1 > 0`
  let K_1 : Set Vec3 := S.collarTubularMap3 '' {u : Vec3 | |euclidNorm3 u - 1| ≤ r_1}
  have hK1_compact : IsCompact K_1 :=
    (isCompact_closedTubShell3 (by linarith)).image_of_continuousOn
      (S.contDiffOn_collarTubularMap3.continuousOn.mono fun u (hu : |euclidNorm3 u - 1| ≤ r_1) =>
        tubShell3_sub_exteriorBall3_half (by norm_num)
          (show |euclidNorm3 u - 1| < 1 / 2 by linarith))
  let B_1 : Set Vec3 := S.collarTubularMap3 '' {u : Vec3 | |euclidNorm3 u - 1| = r_1}
  have hB1_sub_K1 : B_1 ⊆ K_1 :=
    Set.image_mono fun _ (hu : |euclidNorm3 _ - 1| = r_1) => le_of_eq hu
  have hB1_compact : IsCompact B_1 := by
    have hcl : IsClosed {u : Vec3 | |euclidNorm3 u - 1| = r_1} :=
      isClosed_eq
        (((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs)
        continuous_const
    have hc_u : IsCompact {u : Vec3 | |euclidNorm3 u - 1| = r_1} :=
      (isCompact_closedTubShell3 (r := r_1) (by linarith)).of_isClosed_subset hcl
        (fun _ (hu : |euclidNorm3 _ - 1| = r_1) => le_of_eq hu)
    exact hc_u.image_of_continuousOn
      (S.contDiffOn_collarTubularMap3.continuousOn.mono fun u (hu : |euclidNorm3 u - 1| = r_1) =>
        tubShell3_sub_exteriorBall3_half (by norm_num)
          (show |euclidNorm3 u - 1| < 1 / 2 by linarith))
  have hB1_nonempty : B_1.Nonempty := by
    let u₀ : Vec3 := (1 + r_1) • mkVec3 1 0 0
    have hu₀_norm : |euclidNorm3 u₀ - 1| = r_1 := by
      have hc : 0 < 1 + r_1 := by linarith
      have he1 : euclidNormSq3 (mkVec3 1 0 0) = 1 := by
        simp [euclidNormSq3, mkVec3, Fin.sum_univ_three]
      unfold euclidNorm3
      rw [euclidNormSq3_smul, he1, mul_one, Real.sqrt_sq (le_of_lt hc),
          add_sub_cancel_left, abs_of_pos hr1_pos]
    exact ⟨S.collarTubularMap3 u₀, ⟨u₀, hu₀_norm, rfl⟩⟩
  have habs_cont_Wc : ContinuousOn (fun q => |σ_3 q|) W_core :=
    continuous_abs.comp_continuousOn hσ_3_cd.continuousOn
  obtain ⟨q_min, hq_min_B1, hq_min_le⟩ :=
    hB1_compact.exists_isMinOn hB1_nonempty (habs_cont_Wc.mono (hB1_sub_K1.trans hK1_sub_Wc))
  have hm1_pos : 0 < |σ_3 q_min| := by
    rcases hq_min_B1 with ⟨u_m, (hu_m : |euclidNorm3 u_m - 1| = r_1), rfl⟩
    have hu_m_tub : u_m ∈ tubShell3 r_tub := by
      change |euclidNorm3 u_m - 1| < r_tub; linarith
    have hqm_Wc : S.collarTubularMap3 u_m ∈ W_core :=
      hK1_sub_Wc ⟨u_m, le_of_eq hu_m, rfl⟩
    have hqm_W : S.collarTubularMap3 u_m ∈ W_tub := hWc_sub hqm_Wc
    have hnot_H : S.collarTubularMap3 u_m ∉ S.horizonSection3 := by
      intro hH
      have heq1 := (hH_iff _ hqm_W).mp hH
      rw [hleft u_m hu_m_tub] at heq1
      rw [heq1, sub_self, abs_zero] at hu_m
      linarith
    exact abs_pos.mpr (mt (hσ_3_H _ hqm_Wc).mpr hnot_H)
  let δ₀ : ℝ := |σ_3 q_min| / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  -- Every `c ∈ [0, 2 δ₀]` has `{q ∈ W_inv | |σ_3 q| ≤ c}` closed in `ℝ³` and compact
  have hsublevel_compact : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ₀ →
      IsCompact {q ∈ W_inv | |σ_3 q| ≤ c} ∧ IsClosed {q ∈ W_inv | |σ_3 q| ≤ c} := by
    intro c _ hc_le
    have hc_lt : c < |σ_3 q_min| := by dsimp only [δ₀] at hc_le; linarith
    have hcl_Winv_sub_K1 : closure W_inv ⊆ K_1 :=
      closure_minimal (hWinv_sub_Wt1.trans hWt1_sub_K1) hK1_compact.isClosed
    have heq_cl : {q ∈ W_inv | |σ_3 q| ≤ c} = {q ∈ closure W_inv | |σ_3 q| ≤ c} := by
      ext q
      constructor
      · exact fun ⟨hq, hle⟩ => ⟨subset_closure hq, hle⟩
      · rintro ⟨hq_cl, hle⟩
        refine ⟨?_, hle⟩
        by_contra hnot_Winv
        have hq_K1 : q ∈ K_1 := hcl_Winv_sub_K1 hq_cl
        have hq_Wc : q ∈ W_core := hK1_sub_Wc hq_K1
        have hq_col : q ∈ S.W_col := hW_sub (hWc_sub hq_Wc)
        -- Since `q ∉ W_inv`, some `α ∈ [0, 2π]` has `S.spatialFlow3 α q ∉ W_tub₁`
        have hex_α : ∃ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∉ W_tub₁ := by
          by_contra hall_α
          push Not at hall_α
          exact hnot_Winv ⟨hq_col, hall_α⟩
        rcases hex_α with ⟨α, hα_I, hnot_Wt1⟩
        -- Yet `q ∈ closure W_inv` implies `S.spatialFlow3 α q ∈ closure W_tub₁ ⊆ K_1`!
        have hflow_α_cont : ContinuousAt (S.spatialFlow3 α) q := by
          have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (S.spatialFlow3 α) S.W_col :=
            S.contDiffOn_spatialFlow3_vec.comp (contDiffOn_const.prodMk contDiffOn_id)
              fun y hy => ⟨trivial, hy⟩
          exact hcd.continuousOn.continuousAt (S.W_col_open.mem_nhds hq_col)
        have hαq_K1 : S.spatialFlow3 α q ∈ K_1 := by
          have hcl_img : S.spatialFlow3 α q ∈ closure (S.spatialFlow3 α '' W_inv) := by
            rw [mem_closure_iff_nhds]
            intro V hV
            have hpre := hflow_α_cont hV
            rcases mem_closure_iff_nhds.mp hq_cl _ hpre with ⟨y, hy_pre, hy_Winv⟩
            exact ⟨S.spatialFlow3 α y, hy_pre, ⟨y, hy_Winv, rfl⟩⟩
          have himg_sub : S.spatialFlow3 α '' W_inv ⊆ K_1 := by
            rintro _ ⟨y, hy, rfl⟩
            exact hWt1_sub_K1 (hy.2 α hα_I)
          exact (closure_minimal himg_sub hK1_compact.isClosed) hcl_img
        rcases hαq_K1 with ⟨u_α, (hu_α : |euclidNorm3 u_α - 1| ≤ r_1), hu_eq⟩
        have hu_eq_r1 : |euclidNorm3 u_α - 1| = r_1 := by
          rcases eq_or_lt_of_le hu_α with heq_r | hlt_r
          · exact heq_r
          · exfalso
            exact hnot_Wt1 ⟨u_α, hlt_r, hu_eq⟩
        have hαq_B1 : S.spatialFlow3 α q ∈ B_1 := ⟨u_α, hu_eq_r1, hu_eq⟩
        have hge_m1 : |σ_3 q_min| ≤ |σ_3 (S.spatialFlow3 α q)| := hq_min_le hαq_B1
        rw [hσ_3_flow α q hq_Wc] at hge_m1
        linarith
    have hclosed_cl : IsClosed {q ∈ closure W_inv | |σ_3 q| ≤ c} := by
      rw [← isOpen_compl_iff]
      -- Direct sequential/open complement proof:
      have hopen_gt : IsOpen {q ∈ W_core | c < |σ_3 q|} :=
        habs_cont_Wc.isOpen_inter_preimage hWc_open (isOpen_lt continuous_const continuous_id)
      have hcompl_eq : ({q ∈ closure W_inv | |σ_3 q| ≤ c})ᶜ =
          (closure W_inv)ᶜ ∪ {q ∈ W_core | c < |σ_3 q|} := by
        ext q
        simp only [Set.mem_compl_iff, Set.mem_union]
        constructor
        · intro hnot
          by_cases hcl : q ∈ closure W_inv
          · right
            refine ⟨hK1_sub_Wc (hcl_Winv_sub_K1 hcl), ?_⟩
            by_contra hle_c
            push Not at hle_c
            exact hnot ⟨hcl, hle_c⟩
          · exact Or.inl hcl
        · rintro (hnot_cl | ⟨_, hgt⟩) ⟨hcl, hle_c⟩
          · exact hnot_cl hcl
          · linarith
      rw [hcompl_eq]
      exact isClosed_closure.isOpen_compl.union hopen_gt
    rw [heq_cl]
    exact ⟨hK1_compact.of_isClosed_subset hclosed_cl
      (fun q hq => hcl_Winv_sub_K1 hq.1), hclosed_cl⟩
  -- Step 3: Exact first radial derivative `fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (outwardNull4 w))`
  have hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) =
        1 / (1 + (y_S w) ^ 2) := by
    intro w hw
    let q₀ := S.Ψ₃ w
    let v₀ := spatialProj4 (S.outwardNull4 w)
    have hq₀_Wc : q₀ ∈ W_core := hH_sub_Wc ⟨w, hw, rfl⟩
    have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    have hint_hd := hasFDerivAt_intervalIntegral_fin hWc_open
      (hF_σ_cd.of_le h1_le) 0 (2 * Real.pi) hq₀_Wc
    have hσ_hd : HasFDerivAt σ_3
        ((2 * Real.pi)⁻¹ •
          ∑ i : Fin 3,
            (∫ α in (0 : ℝ)..(2 * Real.pi),
              fderiv ℝ F_σ (α, q₀) ((0 : ℝ), basisVecFin 3 i)) •
              coordCLMFin 3 i) q₀ :=
      hint_hd.const_mul (2 * Real.pi)⁻¹
    rw [hσ_hd.fderiv]
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      coordCLMFin, ContinuousLinearMap.proj_apply]
    -- Evaluate `fderiv ℝ F_σ (α, q₀) (0, basisVecFin 3 i)` via slice wrt `q`
    have hslice_eval : ∀ (α : ℝ) (i : Fin 3),
        fderiv ℝ F_σ (α, q₀) ((0 : ℝ), basisVecFin 3 i) =
          fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
            (fderiv ℝ (S.spatialFlow3 α) q₀ (basisVecFin 3 i)) := by
      intro α i
      let w' := S.sphereFlow3 α w
      have hw' : w' ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 α hw
      have hflow_q₀ : S.spatialFlow3 α q₀ = S.Ψ₃ w' := by
        dsimp only [q₀, w']
        exact (S.Ψ₃_sphereFlow3 α (S.unitSphere3_sub_sphereShell3 hw)).symm
      have hq'_W : S.Ψ₃ w' ∈ W_tub := _hH_sub ⟨w', hw', rfl⟩
      have hraw_diff : DifferentiableAt ℝ σ_raw (S.spatialFlow3 α q₀) := by
        rw [hflow_q₀]
        exact ((hσ_raw_cd.contDiffAt (hW_open.mem_nhds hq'_W)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hflow_diff : DifferentiableAt ℝ (S.spatialFlow3 α) q₀ := by
        have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (S.spatialFlow3 α) S.W_col :=
          S.contDiffOn_spatialFlow3_vec.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun y hy => ⟨trivial, hy⟩
        exact ((hcd.contDiffAt (S.W_col_open.mem_nhds (hW_sub (hWc_sub hq₀_Wc)))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hslice_hd : HasFDerivAt (fun q : Vec3 => F_σ (α, q))
          ((fderiv ℝ σ_raw (S.spatialFlow3 α q₀)).comp
            (fderiv ℝ (S.spatialFlow3 α) q₀)) q₀ :=
        hraw_diff.hasFDerivAt.comp q₀ hflow_diff.hasFDerivAt
      have hF_diff : DifferentiableAt ℝ F_σ (α, q₀) :=
        ((hF_σ_cd.contDiffAt ((isOpen_univ.prod hWc_open).mem_nhds ⟨trivial, hq₀_Wc⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasFDerivAt (fun q : Vec3 => (α, q))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) q₀ :=
        (hasFDerivAt_const α q₀).prodMk (hasFDerivAt_id q₀)
      have h1 := (hF_diff.hasFDerivAt.comp q₀ hin).unique hslice_hd
      have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVecFin 3 i)) h1
      rw [hflow_q₀] at happ
      simpa [ContinuousLinearMap.comp_apply] using happ
    simp_rw [hslice_eval]
    -- Pull `∑ i : Fin 3, ... * v₀ i` inside the integral
    have hcont_i : ∀ i : Fin 3,
        Continuous (fun α : ℝ => fderiv ℝ F_σ (α, q₀) ((0 : ℝ), basisVecFin 3 i)) := by
      intro i
      have hdf_c : ContinuousOn (fderiv ℝ F_σ) ((Set.univ : Set ℝ) ×ˢ W_core) :=
        hF_σ_cd.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hWc_open) (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin 3 i)).continuous.comp_continuousOn
        hdf_c).comp_continuous (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hq₀_Wc⟩
    have hint_pull :
        (∑ i : Fin 3,
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
              (fderiv ℝ (S.spatialFlow3 α) q₀ (basisVecFin 3 i))) * v₀ i) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
            (fderiv ℝ (S.spatialFlow3 α) q₀ v₀) := by
      have h_integrand : ∀ α : ℝ,
          (∑ i : Fin 3,
            fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
              (fderiv ℝ (S.spatialFlow3 α) q₀ (basisVecFin 3 i)) * v₀ i) =
          fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
            (fderiv ℝ (S.spatialFlow3 α) q₀ v₀) := by
        intro α
        conv_rhs => rw [vecFin_eq_sum_basisVecFin v₀]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      simp_rw [← h_integrand]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← intervalIntegral.integral_mul_const]
      · intro i _
        have hci : Continuous (fun α : ℝ =>
            fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
              (fderiv ℝ (S.spatialFlow3 α) q₀ (basisVecFin 3 i))) := by
          simpa only [← hslice_eval] using hcont_i i
        exact (hci.mul continuous_const).intervalIntegrable _ _
    rw [hint_pull]
    -- Evaluate integrand at each `α`: `fderiv ℝ σ_raw (S.Ψ₃ w') (spatialProj4 (outwardNull4 w'))`
    have hint_val : ∀ α : ℝ,
        fderiv ℝ σ_raw (S.Ψ₃ (S.sphereFlow3 α w))
          (fderiv ℝ (S.spatialFlow3 α) q₀ v₀) = 1 / (1 + (y_S w) ^ 2) := by
      intro α
      dsimp only [q₀, v₀]
      rw [S.fderiv_spatialFlow3_outwardNull4 α hw]
      let w' := S.sphereFlow3 α w
      have hw' : w' ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 α hw
      have hw'1 : euclidNormSq3 w' = 1 := hw'
      rw [← S.fderiv_collarTubularMap3_radial hw',
          ← S.collarTubularMap3_on_unitSphere3 hw']
      -- Differentiate `R ↦ σ_raw (S.collarTubularMap3 ((1 + R) • w'))` at `R = 0`
      have hq'_W : S.collarTubularMap3 w' ∈ W_tub := by
        rw [S.collarTubularMap3_on_unitSphere3 hw']
        exact _hH_sub ⟨w', hw', rfl⟩
      have hw'_uh : w' ∈ exteriorBall3 (1 / 2 : ℝ) := by
        change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w'
        rw [hw'1]; norm_num
      have hraw_diff : DifferentiableAt ℝ σ_raw (S.collarTubularMap3 w') :=
        ((hσ_raw_cd.contDiffAt (hW_open.mem_nhds hq'_W)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hΞ_diff : DifferentiableAt ℝ S.collarTubularMap3 w' :=
        ((S.contDiffOn_collarTubularMap3.contDiffAt
          ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hw'_uh)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hlin : HasDerivAt (fun R : ℝ => (1 + R) • w') w' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w'
      have hΞ_at : HasFDerivAt S.collarTubularMap3 (fderiv ℝ S.collarTubularMap3 w')
          (((1 : ℝ) + 0) • w') := by
        simpa using hΞ_diff.hasFDerivAt
      have hraw_at : HasFDerivAt σ_raw (fderiv ℝ σ_raw (S.collarTubularMap3 w'))
          (S.collarTubularMap3 (((1 : ℝ) + 0) • w')) := by
        simpa using hraw_diff.hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := σ_raw)
        (f := fun R : ℝ => S.collarTubularMap3 ((1 + R) • w')) hraw_at
        (HasFDerivAt.comp_hasDerivAt 0 (l := S.collarTubularMap3)
          (f := fun R : ℝ => (1 + R) • w') hΞ_at hlin)
      have hev_R : (fun R : ℝ => σ_raw (S.collarTubularMap3 ((1 + R) • w'))) =ᶠ[nhds (0 : ℝ)]
          fun R : ℝ => R * (1 / (1 + (y_S w) ^ 2)) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(0 : ℝ)| < r_tub by simpa using hrt_pos)] with R (hR_abs : |R| < r_tub)
        have hc : 0 < 1 + R := by rw [abs_lt] at hR_abs; linarith
        have hu_sh : (1 + R) • w' ∈ tubShell3 r_tub := by
          change |euclidNorm3 ((1 + R) • w') - 1| < r_tub
          unfold euclidNorm3
          rw [euclidNormSq3_smul, hw'1, mul_one, Real.sqrt_sq (le_of_lt hc), add_sub_cancel_left]
          exact hR_abs
        dsimp only [σ_raw]
        rw [hleft _ hu_sh, radialProj3_smul_pos hc w', radialProj3_eq_self hw',
            hy_flow α w hw]
        have hn : euclidNorm3 ((1 + R) • w') - 1 = R := by
          unfold euclidNorm3
          rw [euclidNormSq3_smul, hw'1, mul_one, Real.sqrt_sq (le_of_lt hc), add_sub_cancel_left]
        rw [hn, mul_one_div]
      have hrhs : HasDerivAt (fun R : ℝ => R * (1 / (1 + (y_S w) ^ 2)))
          (1 / (1 + (y_S w) ^ 2)) 0 := by
        simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (1 / (1 + (y_S w) ^ 2))
      exact (hcomp.congr_of_eventuallyEq hev_R.symm).unique hrhs
    simp_rw [hint_val]
    have hP_ne : (2 * Real.pi) ≠ 0 := ne_of_gt hP_pos
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hP_ne, one_mul]
  exact ⟨W_inv, σ_3, δ₀, hδ₀_pos, hWinv_open, hWinv_sub_Wt1.trans hWt1_sub_W,
    hH_sub_Winv, hWinv_flow, hσ_3_cd.mono hWinv_sub_Wc,
    fun α q hq => hσ_3_flow α q (hWinv_sub_Wc hq),
    fun q hq => hσ_3_Q q (hWinv_sub_Wc hq),
    fun q hq => hσ_3_H q (hWinv_sub_Wc hq),
    hsublevel_compact, hσ_3_rad⟩

/-! ### 6. Boundary-chart path-connectedness and twist-potential collar reachability -/

/-- Local `C^∞` diffeomorphism onto an open Euclidean ball `Metric.ball 0 r` straightening two
smooth scalar functions `g₁, g₂` with `g₁ p = g₂ p = 0` and linearly independent differentials
at `p` into the first two coordinates `z 0, z 1`. -/
lemma exists_two_func_local_diffeo3
    {Ω : Set Vec3} (hΩ : IsOpen Ω) {p : Vec3} (hp : p ∈ Ω)
    {g₁ g₂ : Vec3 → ℝ}
    (hg₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) g₁ Ω)
    (hg₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) g₂ Ω)
    (hg₁_0 : g₁ p = 0) (hg₂_0 : g₂ p = 0)
    (hindep : ∀ c₁ c₂ : ℝ,
      c₁ • fderiv ℝ g₁ p + c₂ • fderiv ℝ g₂ p = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ (U_p : Set Vec3) (r : ℝ) (F G : Vec3 → Vec3),
      0 < r ∧ IsOpen U_p ∧ p ∈ U_p ∧ U_p ⊆ Ω ∧
      ContinuousOn F U_p ∧ ContinuousOn G (Metric.ball (0 : Vec3) r) ∧
      MapsTo F U_p (Metric.ball (0 : Vec3) r) ∧
      MapsTo G (Metric.ball (0 : Vec3) r) U_p ∧
      (∀ y ∈ U_p, G (F y) = y) ∧
      (∀ z ∈ Metric.ball (0 : Vec3) r, F (G z) = z) ∧
      F p = 0 ∧ G 0 = p ∧
      (∀ y ∈ U_p, F y 0 = g₁ y ∧ F y 1 = g₂ y) := by
  let L₁ : Vec3 →L[ℝ] ℝ := fderiv ℝ g₁ p
  let L₂ : Vec3 →L[ℝ] ℝ := fderiv ℝ g₂ p
  let a : Vec3 := fun i => L₁ (basisVec3 i)
  let b : Vec3 := fun i => L₂ (basisVec3 i)
  let c : Vec3 := cross3 a b
  have hc_norm_ne : euclidNormSq3 c ≠ 0 := by
    intro hc0
    have hc_zero : c = 0 := (euclidNormSq3_eq_zero_iff c).mp hc0
    have hc0' : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [c, cross3] using congr_fun hc_zero 0
    have hc1' : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [c, cross3] using congr_fun hc_zero 1
    have hc2' : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [c, cross3] using congr_fun hc_zero 2
    have hL₁_ne : L₁ ≠ 0 := by
      intro h0
      have := (hindep 1 0 (by simp [L₁, h0])).1
      norm_num at this
    have hex_i : ∃ i₀ : Fin 3, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hL₁_ne
      ext v
      rw [vec3_eq_sum_basisVec3 v, map_sum]
      simp only [map_smul, smul_eq_mul, _root_.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      change v i * a i = 0
      rw [hall i, mul_zero]
    rcases hex_i with ⟨i₀, hai₀⟩
    have hdep : (b i₀) • L₁ + (-a i₀) • L₂ = 0 := by
      ext v
      have hrel : ∀ j : Fin 3, b i₀ * a j + -a i₀ * b j = 0 := by
        intro j
        fin_cases i₀ <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith
      rw [vec3_eq_sum_basisVec3 v]
      simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply,
        map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact hrel j
    have := (hindep (b i₀) (-a i₀) hdep).2
    exact hai₀ (neg_eq_zero.mp this)
  let F : Vec3 → Vec3 := fun y =>
    (g₁ y) • basisVec3 0 + (g₂ y) • basisVec3 1 +
      (∑ i : Fin 3, c i * (y i - p i)) • basisVec3 2
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F Ω := by
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 => ∑ i : Fin 3, c i * (y i - p i)) Ω :=
      ContDiffOn.sum fun i _ =>
        contDiffOn_const.mul ((coordCLM3 i).contDiff.contDiffOn.sub contDiffOn_const)
    exact ((hg₁_cd.smul contDiffOn_const).add (hg₂_cd.smul contDiffOn_const)).add
      (h3.smul contDiffOn_const)
  have hF_p : F p = 0 := by
    ext k
    fin_cases k <;> simp [F, hg₁_0, hg₂_0, basisVec3]
  have hg₁_diff : DifferentiableAt ℝ g₁ p :=
    ((hg₁_cd.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  have hg₂_diff : DifferentiableAt ℝ g₂ p :=
    ((hg₂_cd.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  let L₃ : Vec3 →L[ℝ] ℝ := ∑ i : Fin 3, (c i) • coordCLM3 i
  have hF_hd : HasFDerivAt F
      (L₁.smulRight (basisVec3 0) + L₂.smulRight (basisVec3 1) +
        L₃.smulRight (basisVec3 2)) p := by
    have hk3 : HasFDerivAt (fun y : Vec3 => ∑ i : Fin 3, c i * (y i - p i)) L₃ p := by
      dsimp only [L₃]
      refine HasFDerivAt.fun_sum fun i _ => ?_
      simpa using (((coordCLM3 i).hasFDerivAt (x := p)).sub_const (p i)).const_mul (c i)
    exact ((hg₁_diff.hasFDerivAt.smul_const (basisVec3 0)).add
      (hg₂_diff.hasFDerivAt.smul_const (basisVec3 1))).add
      (hk3.smul_const (basisVec3 2))
  have hdet : ((fderiv ℝ F p : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    rw [hF_hd.fderiv]
    apply det_clm3_ne_zero_of_ker_trivial
    intro v hv
    have hc0 := congr_fun hv 0
    have hc1 := congr_fun hv 1
    have hc2 := congr_fun hv 2
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, L₃,
      _root_.sum_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      basisVec3, coordCLM3_apply, smul_eq_mul] at hc0 hc1 hc2
    have h0_ne1 : (0 : Fin 3) ≠ 1 := by decide
    have h0_ne2 : (0 : Fin 3) ≠ 2 := by decide
    have h1_ne0 : (1 : Fin 3) ≠ 0 := by decide
    have h1_ne2 : (1 : Fin 3) ≠ 2 := by decide
    have h2_ne0 : (2 : Fin 3) ≠ 0 := by decide
    have h2_ne1 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h0_ne1, h0_ne2, h1_ne0, h1_ne2, h2_ne0, h2_ne1,
      mul_one, mul_zero, add_zero, zero_add] at hc0 hc1 hc2
    have hav : (∑ i : Fin 3, a i * v i) = 0 := by
      rw [vec3_eq_sum_basisVec3 v, map_sum] at hc0
      simpa only [map_smul, smul_eq_mul, mul_comm, a] using hc0
    have hbv : (∑ i : Fin 3, b i * v i) = 0 := by
      rw [vec3_eq_sum_basisVec3 v, map_sum] at hc1
      simpa only [map_smul, smul_eq_mul, mul_comm, b] using hc1
    ext k
    have hid : euclidNormSq3 c * v k =
        (cross3 b c k) * (∑ i : Fin 3, a i * v i) +
        (cross3 c a k) * (∑ i : Fin 3, b i * v i) +
        (c k) * (∑ i : Fin 3, c i * v i) := by
      fin_cases k <;>
        simp only [c, euclidNormSq3, cross3, Fin.sum_univ_three, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [hav, hbv, hc2] at hid
    simp only [mul_zero, add_zero, Pi.zero_apply] at hid ⊢
    exact (mul_eq_zero.mp hid).resolve_left hc_norm_ne
  obtain ⟨U', V', G, hU'_open, hp_U', hU'_sub, hV'_open, hFp_V', hG_cd,
    hF_maps', hG_maps', hGF', hFG'⟩ :=
    exists_smooth_local_inverse3 hΩ hF_cd hp hdet
  rw [hF_p] at hFp_V'
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV'_open 0 hFp_V'
  let B_r : Set Vec3 := Metric.ball (0 : Vec3) r
  let U_p : Set Vec3 := {y ∈ U' | F y ∈ B_r}
  have hF_cont_U' : ContinuousOn F U' := (hF_cd.mono hU'_sub).continuousOn
  have hUp_open : IsOpen U_p := hF_cont_U'.isOpen_inter_preimage hU'_open Metric.isOpen_ball
  have hp_Up : p ∈ U_p := ⟨hp_U', by rw [hF_p]; exact Metric.mem_ball_self hr_pos⟩
  have hUp_sub_U' : U_p ⊆ U' := fun _ hy => hy.1
  have hG_maps : MapsTo G B_r U_p := by
    intro z hz
    refine ⟨hG_maps' (hball_sub hz), ?_⟩
    rw [hFG' z (hball_sub hz)]
    exact hz
  have hG0 : G 0 = p := by
    have := hGF' p hp_U'
    rwa [hF_p] at this
  have hF_coords : ∀ y ∈ U_p, F y 0 = g₁ y ∧ F y 1 = g₂ y := by
    intro y _
    constructor <;> simp [F, basisVec3]
  exact ⟨U_p, r, F, G, hr_pos, hUp_open, hp_Up, hUp_sub_U'.trans hU'_sub,
    hF_cont_U'.mono hUp_sub_U', hG_cd.continuousOn.mono hball_sub,
    fun _ hy => hy.2, hG_maps,
    fun y hy => hGF' y hy.1, fun z hz => hFG' z (hball_sub hz),
    hF_p, hG0, hF_coords⟩

/-- One-function specialization of `exists_two_func_local_diffeo3`: straightens a single smooth
function `g₁` with `g₁ p = 0` and `fderiv ℝ g₁ p ≠ 0` into coordinate `z 0`. -/
lemma exists_one_func_local_diffeo3
    {Ω : Set Vec3} (hΩ : IsOpen Ω) {p : Vec3} (hp : p ∈ Ω)
    {g₁ : Vec3 → ℝ} (hg₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) g₁ Ω)
    (hg₁_0 : g₁ p = 0) (hne : fderiv ℝ g₁ p ≠ 0) :
    ∃ (U_p : Set Vec3) (r : ℝ) (F G : Vec3 → Vec3),
      0 < r ∧ IsOpen U_p ∧ p ∈ U_p ∧ U_p ⊆ Ω ∧
      ContinuousOn F U_p ∧ ContinuousOn G (Metric.ball (0 : Vec3) r) ∧
      MapsTo F U_p (Metric.ball (0 : Vec3) r) ∧
      MapsTo G (Metric.ball (0 : Vec3) r) U_p ∧
      (∀ y ∈ U_p, G (F y) = y) ∧
      (∀ z ∈ Metric.ball (0 : Vec3) r, F (G z) = z) ∧
      F p = 0 ∧ G 0 = p ∧
      (∀ y ∈ U_p, F y 0 = g₁ y) := by
  have hex_i : ∃ i₀ : Fin 3, fderiv ℝ g₁ p (basisVec3 i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext v
    rw [vec3_eq_sum_basisVec3 v, map_sum]
    simp only [map_smul, smul_eq_mul, _root_.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
  rcases hex_i with ⟨i₀, hi₀⟩
  let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
  have hi₁_ne : i₁ ≠ i₀ := by
    fin_cases i₀ <;> decide
  let g₂ : Vec3 → ℝ := fun y => y i₁ - p i₁
  have hg₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) g₂ Ω :=
    (coordCLM3 i₁).contDiff.contDiffOn.sub contDiffOn_const
  have hg₂_hd : HasFDerivAt g₂ (coordCLM3 i₁) p :=
    ((coordCLM3 i₁).hasFDerivAt (x := p)).sub_const (p i₁)
  have hindep : ∀ c₁ c₂ : ℝ,
      c₁ • fderiv ℝ g₁ p + c₂ • fderiv ℝ g₂ p = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    rw [hg₂_hd.fderiv] at h0
    have hev₀ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i₀)) h0
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      coordCLM3_apply, basisVec3, hi₁_ne, ↓reduceIte, smul_eq_mul, mul_zero, add_zero] at hev₀
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hev₀).resolve_right hi₀
    have hev₁ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i₁)) h0
    simp only [hc₁, zero_smul, zero_add, _root_.smul_apply, _root_.zero_apply,
      coordCLM3_apply, basisVec3, ↓reduceIte, smul_eq_mul, mul_one] at hev₁
    exact ⟨hc₁, hev₁⟩
  obtain ⟨U_p, r, F, G, hr, hUo, hpU, hUΩ, hFc, hGc, hFm, hGm, hGF, hFG, hFp, hG0, hcoords⟩ :=
    exists_two_func_local_diffeo3 hΩ hp hg₁_cd hg₂_cd hg₁_0 (by simp [g₂]) hindep
  exact ⟨U_p, r, F, G, hr, hUo, hpU, hUΩ, hFc, hGc, hFm, hGm, hGF, hFG, hFp, hG0,
    fun y hy => (hcoords y hy).1⟩

/-- Path-connectedness and origin-density of half-balls and quarter-balls in `Metric.ball 0 r`. -/
private lemma convex_ball_quadrant_props3 {r : ℝ} (hr : 0 < r) :
    IsPathConnected {z ∈ Metric.ball (0 : Vec3) r | 0 ≤ z 0} ∧
    {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0}.Nonempty ∧
    IsPathConnected {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0} ∧
    IsPathConnected {z ∈ Metric.ball (0 : Vec3) r | 0 ≤ z 0 ∧ 0 ≤ z 1} ∧
    {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1}.Nonempty ∧
    IsPathConnected {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1} ∧
    (∀ n : ℕ,
      (![(r / ((n : ℝ) + 2)), 0, 0] : Vec3) ∈
        {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1}) ∧
    Tendsto (fun n : ℕ => (![(r / ((n : ℝ) + 2)), 0, 0] : Vec3)) atTop (nhds 0) := by
  have h0_ball : (0 : Vec3) ∈ Metric.ball (0 : Vec3) r := Metric.mem_ball_self hr
  have hseq_mem : ∀ n : ℕ,
      (![(r / ((n : ℝ) + 2)), 0, 0] : Vec3) ∈
        {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1} := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have hpos : 0 < r / ((n : ℝ) + 2) := div_pos hr (by linarith)
    have hlt : r / ((n : ℝ) + 2) < r := div_lt_self hr hden
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      intro k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs]
      · rwa [abs_of_pos hpos]
      · simpa using hr
      · simpa using hr
    · simpa using hpos
    · simp
  have hseq_lim :
      Tendsto (fun n : ℕ => (![(r / ((n : ℝ) + 2)), 0, 0] : Vec3)) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply]
    · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := r)).div_atTop h1
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hconv_ge0 : Convex ℝ {z : Vec3 | 0 ≤ z 0} := by
    intro x hx y hy a b ha hb _
    show 0 ≤ (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hconv_ge1 : Convex ℝ {z : Vec3 | 0 ≤ z 1} := by
    intro x hx y hy a b ha hb _
    show 0 ≤ (a • x + b • y) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hconv_gt0 : Convex ℝ {z : Vec3 | 0 < z 0} := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      nlinarith [ (show 0 < y 0 from hy) ]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
  have hB : Convex ℝ (Metric.ball (0 : Vec3) r) := convex_ball (0 : Vec3) r
  have hQ_ne : {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1}.Nonempty :=
    ⟨_, hseq_mem 0⟩
  have hH_ne : {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0}.Nonempty :=
    ⟨_, (hseq_mem 0).1, (hseq_mem 0).2.1⟩
  refine ⟨(hB.inter hconv_ge0).isPathConnected ⟨0, h0_ball, show 0 ≤ (0 : Vec3) 0 from le_rfl⟩,
    hH_ne,
    (hB.inter hconv_gt0).isPathConnected hH_ne,
    (hB.inter (hconv_ge0.inter hconv_ge1)).isPathConnected
      ⟨0, h0_ball, show 0 ≤ (0 : Vec3) 0 from le_rfl, show 0 ≤ (0 : Vec3) 1 from le_rfl⟩,
    hQ_ne,
    (hB.inter (hconv_gt0.inter hconv_ge1)).isPathConnected hQ_ne,
    hseq_mem, hseq_lim⟩

/-- **Connected-Component Path-Connectedness and Collar Reachability** (Radu `arXiv:2609.23872v3`,
Proposition 2.5): whenever `{σ_3 = δ_minus}` has nonvanishing gradient in `S.Q` and meets the
spatial ergosurface `{g(T, T)(0, ·) = 0}` transversely, every connected component `D` of
`D0 = {q ∈ S.Q | 0 ≤ g(T, T)(0, q)} \ C_minus` has `D ∩ {g(T, T) > 0}` path-connected and
`D ∩ {g(T, T) > 0} ∩ C_plus` nonempty. -/
theorem component_meets_collar_of_transverse
    (S : RotatingDegenerateVacuumExterior4)
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ} {δ_minus δ_plus : ℝ}
    (hWinv_open : IsOpen W_inv)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_Q : ∀ q ∈ W_inv, q ∈ S.Q ↔ 0 < σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 → σ_3 q = 0)
    (hK_minus_closed : IsClosed {q ∈ W_inv | |σ_3 q| ≤ δ_minus})
    (hδ_pos : 0 < δ_minus) (hδ_lt : δ_minus < δ_plus)
    (hgrad_σ : ∀ q ∈ W_inv ∩ S.Q, σ_3 q = δ_minus → fderiv ℝ σ_3 q ≠ 0)
    (htransv : ∀ q ∈ W_inv ∩ S.Q,
      σ_3 q = δ_minus →
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 →
      ∀ c₁ c₂ : ℝ,
        c₁ • fderiv ℝ (fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)) q +
        c₂ • fderiv ℝ σ_3 q = 0 → c₁ = 0 ∧ c₂ = 0) :
    let C_minus := {q ∈ W_inv | |σ_3 q| < δ_minus} ∩ S.Q
    let C_plus := {q ∈ W_inv | |σ_3 q| < δ_plus} ∩ S.Q
    let D0 := {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_minus
    ∀ q₀ ∈ D0,
      let D := connectedComponentIn D0 q₀
      IsPathConnected (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ∧
      (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ∩ C_plus).Nonempty := by
  dsimp only
  let f_T : Vec3 → ℝ := fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)
  let W_minus : Set Vec3 := {q ∈ W_inv | |σ_3 q| < δ_minus}
  let C_minus : Set Vec3 := W_minus ∩ S.Q
  let C_plus : Set Vec3 := {q ∈ W_inv | |σ_3 q| < δ_plus} ∩ S.Q
  let K_minus : Set Vec3 := {q ∈ W_inv | |σ_3 q| ≤ δ_minus}
  let D0 : Set Vec3 := {q ∈ S.Q | 0 ≤ f_T q} \ C_minus
  have hf_T_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_T S.Ω₃ := by
    have hg00 : f_T = fun q => S.g (spacetimePoint4 0 q) 0 0 := by
      ext q; exact S.killingNorm_stationary_eq_g00 _
    rw [hg00]
    exact (S.vacuum.smooth 0 0).comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
      show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      simpa using hq
  have hf_T_grad_ne : ∀ p ∈ S.Q, f_T p = 0 → fderiv ℝ f_T p ≠ 0 := by
    intro p hpQ hp0 hzero
    have hx_ergo : spacetimePoint4 0 p ∈ S.ergosurface :=
      ⟨by
        unfold RotatingDegenerateVacuumExterior4.exteriorDomain stationaryCylinder4
        simpa using hpQ, hp0⟩
    obtain ⟨i, hi_ne⟩ := S.ergosurface_exists_spatial_pderiv_ne_zero hx_ergo
    apply hi_ne
    have h4_diff : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 p) := by
      have hg00 : killingNorm4 stationaryVec4 S.g = fun x => S.g x 0 0 := by
        ext x; exact S.killingNorm_stationary_eq_g00 x
      rw [hg00]
      exact (((S.vacuum.smooth 0 0).contDiffAt
        ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds
          (by simpa [stationaryCylinder4] using S.Q_sub_Ω₃ hpQ))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hrel := pderiv3_comp_spacetimePoint4_zero h4_diff i
    change pderiv3 i f_T p = _ at hrel
    rw [← hrel]
    unfold pderiv3
    rw [hzero]
    rfl
  have hW_minus_open : IsOpen W_minus :=
    (continuous_abs.comp_continuousOn hσ_cd.continuousOn).isOpen_inter_preimage
      hWinv_open (isOpen_lt continuous_id continuous_const)
  have hC_plus_open : IsOpen C_plus :=
    ((continuous_abs.comp_continuousOn hσ_cd.continuousOn).isOpen_inter_preimage
      hWinv_open (isOpen_lt continuous_id continuous_const)).inter S.isOpen_Q
  have hH_sub_Wm : S.horizonSection3 ⊆ W_minus := fun q hq =>
    ⟨hH_sub_Winv hq, by rw [hσ_H q (hH_sub_Winv hq) hq, abs_zero]; exact hδ_pos⟩
  have hD0_compact : IsCompact D0 :=
    S.isCompact_closedErgoregion3_diff_open hW_minus_open hH_sub_Wm
  have hCm_sub_Km : C_minus ⊆ K_minus := fun _ hq => ⟨hq.1.1, le_of_lt hq.1.2⟩
  -- Step 1: 4-case local convex boundary chart at every `p ∈ D0`
  have hex_chart : ∀ p ∈ D0,
      ∃ U_p : Set Vec3,
        IsOpen U_p ∧ p ∈ U_p ∧
        IsPathConnected (U_p ∩ D0) ∧
        (U_p ∩ D0 ∩ {y | 0 < f_T y}).Nonempty ∧
        IsPathConnected (U_p ∩ D0 ∩ {y | 0 < f_T y}) ∧
        p ∈ closure (U_p ∩ D0 ∩ {y | 0 < f_T y}) := by
    intro p hp
    have hpQ : p ∈ S.Q := hp.1.1
    have hp_ge0 : 0 ≤ f_T p := hp.1.2
    have hp_not_Cm : p ∉ C_minus := hp.2
    by_cases hp_Km : p ∈ K_minus
    · -- `p ∈ K_minus ∩ D0` ⇒ `p ∈ W_inv ∩ S.Q` and `σ_3 p = δ_minus`
      have hp_Winv : p ∈ W_inv := hp_Km.1
      have hp_σ_pos : 0 < σ_3 p := (hσ_Q p hp_Winv).mp hpQ
      have hp_σ_le : σ_3 p ≤ δ_minus := by
        have := hp_Km.2; rwa [abs_of_pos hp_σ_pos] at this
      have hp_σ_eq : σ_3 p = δ_minus := by
        by_contra hne
        exact hp_not_Cm ⟨⟨hp_Winv, by rw [abs_of_pos hp_σ_pos]; exact lt_of_le_of_ne hp_σ_le hne⟩, hpQ⟩
      let g_σ : Vec3 → ℝ := fun y => σ_3 y - δ_minus
      rcases eq_or_lt_of_le hp_ge0 with hp_f0 | hp_fpos
      · -- Case 4: Corner `σ_3 p = δ_minus` and `f_T p = 0`
        let Ω : Set Vec3 := W_inv ∩ S.Q
        have hΩ_open : IsOpen Ω := hWinv_open.inter S.isOpen_Q
        have hp_Ω : p ∈ Ω := ⟨hp_Winv, hpQ⟩
        have hf_Ω : ContDiffOn ℝ (⊤ : ℕ∞) f_T Ω :=
          hf_T_cd.mono fun _ hy => S.Q_sub_Ω₃ hy.2
        have hg_Ω : ContDiffOn ℝ (⊤ : ℕ∞) g_σ Ω :=
          (hσ_cd.mono fun _ hy => hy.1).sub contDiffOn_const
        have hg_diff_p : DifferentiableAt ℝ σ_3 p :=
          ((hσ_cd.contDiffAt (hWinv_open.mem_nhds hp_Winv)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hfg_deriv : fderiv ℝ g_σ p = fderiv ℝ σ_3 p :=
          (hg_diff_p.hasFDerivAt.sub_const δ_minus).fderiv
        have hindep : ∀ c₁ c₂ : ℝ,
            c₁ • fderiv ℝ f_T p + c₂ • fderiv ℝ g_σ p = 0 → c₁ = 0 ∧ c₂ = 0 := by
          rw [hfg_deriv]; exact htransv p hp_Ω hp_σ_eq hp_f0.symm
        obtain ⟨U_p, r, F, G, hr, hUo, hpU, hUΩ, _, hGc, hFm, hGm, hGF, hFG, _, hG0, hcoords⟩ :=
          exists_two_func_local_diffeo3 hΩ_open hp_Ω hf_Ω hg_Ω hp_f0.symm
            (by simp [g_σ, hp_σ_eq]) hindep
        obtain ⟨_, _, _, hQ_nn_pc, hQ_pos_ne, hQ_pos_pc, hseq_mem, hseq_lim⟩ :=
          convex_ball_quadrant_props3 hr
        have hD0_eq : U_p ∩ D0 = G '' {z ∈ Metric.ball (0 : Vec3) r | 0 ≤ z 0 ∧ 0 ≤ z 1} := by
          ext y
          constructor
          · rintro ⟨hyU, hyD0⟩
            have hyΩ : y ∈ Ω := hUΩ hyU
            have hy_σ_pos : 0 < σ_3 y := (hσ_Q y hyΩ.1).mp hyΩ.2
            have hy_σ_ge : δ_minus ≤ σ_3 y := by
              by_contra hlt; push Not at hlt
              exact hyD0.2 ⟨⟨hyΩ.1, by rwa [abs_of_pos hy_σ_pos]⟩, hyΩ.2⟩
            refine ⟨F y, ⟨hFm hyU, ?_, ?_⟩, hGF y hyU⟩
            · rw [(hcoords y hyU).1]; exact hyD0.1.2
            · rw [(hcoords y hyU).2]; dsimp [g_σ]; linarith
          · rintro ⟨z, ⟨hzB, hz0, hz1⟩, rfl⟩
            have hyU : G z ∈ U_p := hGm hzB
            have hyΩ : G z ∈ Ω := hUΩ hyU
            have hc := hcoords (G z) hyU
            rw [hFG z hzB] at hc
            have hσ_ge : δ_minus ≤ σ_3 (G z) := by dsimp [g_σ] at hc; linarith [hc.2]
            refine ⟨hyU, ⟨hyΩ.2, by linarith [hc.1]⟩, ?_⟩
            rintro ⟨⟨_, habs⟩, _⟩
            have hσ_pos : 0 < σ_3 (G z) := (hσ_Q (G z) hyΩ.1).mp hyΩ.2
            rw [abs_of_pos hσ_pos] at habs; linarith
        have hWp_eq : U_p ∩ D0 ∩ {y | 0 < f_T y} =
            G '' {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0 ∧ 0 ≤ z 1} := by
          ext y
          constructor
          · rintro ⟨⟨hyU, hyD0⟩, hy_pos⟩
            rcases (Set.ext_iff.mp hD0_eq y).mp ⟨hyU, hyD0⟩ with ⟨z, ⟨hzB, _, hz1⟩, hGz⟩
            have hz_eq : z = F y := by rw [← hGz, hFG z hzB]
            refine ⟨z, ⟨hzB, ?_, hz1⟩, hGz⟩
            rw [hz_eq, (hcoords y hyU).1]; exact hy_pos
          · rintro ⟨z, ⟨hzB, hz0, hz1⟩, rfl⟩
            have hmemD : G z ∈ U_p ∩ D0 :=
              (Set.ext_iff.mp hD0_eq (G z)).mpr ⟨z, ⟨hzB, le_of_lt hz0, hz1⟩, rfl⟩
            have hc := (hcoords (G z) hmemD.1).1
            rw [hFG z hzB] at hc
            exact ⟨hmemD, show 0 < f_T (G z) by linarith⟩
        have hp_cl : p ∈ closure (U_p ∩ D0 ∩ {y | 0 < f_T y}) := by
          rw [hWp_eq, ← hG0]
          have hG_at0 : ContinuousAt G 0 :=
            (hGc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
          exact mem_closure_of_tendsto (hG_at0.tendsto.comp hseq_lim)
            (Eventually.of_forall fun n => ⟨_, hseq_mem n, rfl⟩)
        refine ⟨U_p, hUo, hpU, ?_, ?_, ?_, hp_cl⟩
        · rw [hD0_eq]
          exact hQ_nn_pc.image' (hGc.mono fun _ hz => hz.1)
        · rw [hWp_eq]; exact hQ_pos_ne.image G
        · rw [hWp_eq]
          exact hQ_pos_pc.image' (hGc.mono fun _ hz => hz.1)
      · -- Case 3: `{σ_3 = δ_minus}` inside open ergoregion `0 < f_T p`
        let Ω : Set Vec3 := {y ∈ W_inv ∩ S.Q | 0 < f_T y}
        have hΩ_open : IsOpen Ω :=
          (hf_T_cd.continuousOn.mono fun _ hy => S.Q_sub_Ω₃ hy.2).isOpen_inter_preimage
            (hWinv_open.inter S.isOpen_Q) (isOpen_lt continuous_const continuous_id)
        have hp_Ω : p ∈ Ω := ⟨⟨hp_Winv, hpQ⟩, hp_fpos⟩
        have hg_Ω : ContDiffOn ℝ (⊤ : ℕ∞) g_σ Ω :=
          (hσ_cd.mono fun _ hy => hy.1.1).sub contDiffOn_const
        have hg_diff_p : DifferentiableAt ℝ σ_3 p :=
          ((hσ_cd.contDiffAt (hWinv_open.mem_nhds hp_Winv)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hfg_ne : fderiv ℝ g_σ p ≠ 0 := by
          rw [(hg_diff_p.hasFDerivAt.sub_const δ_minus).fderiv]
          exact hgrad_σ p ⟨hp_Winv, hpQ⟩ hp_σ_eq
        obtain ⟨U_p, r, F, G, hr, hUo, hpU, hUΩ, _, hGc, hFm, hGm, hGF, hFG, _, _, hcoord⟩ :=
          exists_one_func_local_diffeo3 hΩ_open hp_Ω hg_Ω (by simp [g_σ, hp_σ_eq]) hfg_ne
        obtain ⟨hH_nn_pc, _, _, _, _, _, _, _⟩ := convex_ball_quadrant_props3 hr
        have hD0_eq : U_p ∩ D0 = G '' {z ∈ Metric.ball (0 : Vec3) r | 0 ≤ z 0} := by
          ext y
          constructor
          · rintro ⟨hyU, hyD0⟩
            have hyΩ : y ∈ Ω := hUΩ hyU
            have hy_σ_pos : 0 < σ_3 y := (hσ_Q y hyΩ.1.1).mp hyΩ.1.2
            have hy_σ_ge : δ_minus ≤ σ_3 y := by
              by_contra hlt; push Not at hlt
              exact hyD0.2 ⟨⟨hyΩ.1.1, by rwa [abs_of_pos hy_σ_pos]⟩, hyΩ.1.2⟩
            refine ⟨F y, ⟨hFm hyU, ?_⟩, hGF y hyU⟩
            rw [hcoord y hyU]; dsimp [g_σ]; linarith
          · rintro ⟨z, ⟨hzB, hz0⟩, rfl⟩
            have hyU : G z ∈ U_p := hGm hzB
            have hyΩ : G z ∈ Ω := hUΩ hyU
            have hc := hcoord (G z) hyU
            rw [hFG z hzB] at hc
            have hσ_ge : δ_minus ≤ σ_3 (G z) := by dsimp [g_σ] at hc; linarith
            refine ⟨hyU, ⟨hyΩ.1.2, le_of_lt hyΩ.2⟩, ?_⟩
            rintro ⟨⟨_, habs⟩, _⟩
            have hσ_pos : 0 < σ_3 (G z) := (hσ_Q (G z) hyΩ.1.1).mp hyΩ.1.2
            rw [abs_of_pos hσ_pos] at habs; linarith
        have hWp_eq : U_p ∩ D0 ∩ {y | 0 < f_T y} = U_p ∩ D0 := by
          ext y
          exact ⟨fun h => h.1, fun ⟨hyU, hyD0⟩ => ⟨⟨hyU, hyD0⟩, (hUΩ hyU).2⟩⟩
        have hpc : IsPathConnected (U_p ∩ D0) := by
          rw [hD0_eq]; exact hH_nn_pc.image' (hGc.mono fun _ hz => hz.1)
        refine ⟨U_p, hUo, hpU, hpc, ?_, ?_, ?_⟩
        · rw [hWp_eq]; exact ⟨p, hpU, hp⟩
        · rwa [hWp_eq]
        · rw [hWp_eq]; exact subset_closure ⟨hpU, hp⟩
    · -- `p ∉ K_minus` (`Ω₀ := S.Q \ K_minus` is an open neighborhood of `p` disjoint from `C_minus`)
      let Ω₀ : Set Vec3 := S.Q \ K_minus
      have hΩ₀_open : IsOpen Ω₀ := S.isOpen_Q.sdiff hK_minus_closed
      have hp_Ω₀ : p ∈ Ω₀ := ⟨hpQ, hp_Km⟩
      rcases eq_or_lt_of_le hp_ge0 with hp_f0 | hp_fpos
      · -- Case 2: Ergosurface point `f_T p = 0` outside `K_minus`
        have hf_Ω₀ : ContDiffOn ℝ (⊤ : ℕ∞) f_T Ω₀ :=
          hf_T_cd.mono fun _ hy => S.Q_sub_Ω₃ hy.1
        have hf_at_Ω₀ : fderiv ℝ f_T p ≠ 0 := hf_T_grad_ne p hpQ hp_f0.symm
        obtain ⟨U_p, r, F, G, hr, hUo, hpU, hUΩ, _, hGc, hFm, hGm, hGF, hFG, _, hG0, hcoord⟩ :=
          exists_one_func_local_diffeo3 hΩ₀_open hp_Ω₀ hf_Ω₀ hp_f0.symm hf_at_Ω₀
        obtain ⟨hH_nn_pc, hH_pos_ne, hH_pos_pc, _, _, _, hseq_mem, hseq_lim⟩ :=
          convex_ball_quadrant_props3 hr
        have hD0_eq : U_p ∩ D0 = G '' {z ∈ Metric.ball (0 : Vec3) r | 0 ≤ z 0} := by
          ext y
          constructor
          · rintro ⟨hyU, hyD0⟩
            refine ⟨F y, ⟨hFm hyU, ?_⟩, hGF y hyU⟩
            rw [hcoord y hyU]; exact hyD0.1.2
          · rintro ⟨z, ⟨hzB, hz0⟩, rfl⟩
            have hyU : G z ∈ U_p := hGm hzB
            have hyΩ : G z ∈ Ω₀ := hUΩ hyU
            have hc := hcoord (G z) hyU
            rw [hFG z hzB] at hc
            exact ⟨hyU, ⟨hyΩ.1, by linarith⟩, fun hCm => hyΩ.2 (hCm_sub_Km hCm)⟩
        have hWp_eq : U_p ∩ D0 ∩ {y | 0 < f_T y} =
            G '' {z ∈ Metric.ball (0 : Vec3) r | 0 < z 0} := by
          ext y
          constructor
          · rintro ⟨⟨hyU, _⟩, hy_pos⟩
            refine ⟨F y, ⟨hFm hyU, ?_⟩, hGF y hyU⟩
            rw [hcoord y hyU]; exact hy_pos
          · rintro ⟨z, ⟨hzB, hz0⟩, rfl⟩
            have hmemD : G z ∈ U_p ∩ D0 :=
              (Set.ext_iff.mp hD0_eq (G z)).mpr ⟨z, ⟨hzB, le_of_lt hz0⟩, rfl⟩
            have hc := hcoord (G z) hmemD.1
            rw [hFG z hzB] at hc
            exact ⟨hmemD, show 0 < f_T (G z) by linarith⟩
        have hp_cl : p ∈ closure (U_p ∩ D0 ∩ {y | 0 < f_T y}) := by
          rw [hWp_eq, ← hG0]
          have hG_at0 : ContinuousAt G 0 :=
            (hGc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
          exact mem_closure_of_tendsto (hG_at0.tendsto.comp hseq_lim)
            (Eventually.of_forall fun n => ⟨_, ⟨(hseq_mem n).1, (hseq_mem n).2.1⟩, rfl⟩)
        refine ⟨U_p, hUo, hpU, ?_, ?_, ?_, hp_cl⟩
        · rw [hD0_eq]; exact hH_nn_pc.image' (hGc.mono fun _ hz => hz.1)
        · rw [hWp_eq]; exact hH_pos_ne.image G
        · rw [hWp_eq]; exact hH_pos_pc.image' (hGc.mono fun _ hz => hz.1)
      · -- Case 1: Interior point `0 < f_T p` outside `K_minus`
        let Ω₁ : Set Vec3 := {y ∈ Ω₀ | 0 < f_T y}
        have hΩ₁_open : IsOpen Ω₁ :=
          (hf_T_cd.continuousOn.mono fun _ hy => S.Q_sub_Ω₃ hy.1).isOpen_inter_preimage
            hΩ₀_open (isOpen_lt continuous_const continuous_id)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ₁_open p ⟨hp_Ω₀, hp_fpos⟩
        let U_p : Set Vec3 := Metric.ball p r
        have hpU : p ∈ U_p := Metric.mem_ball_self hr
        have hUp_sub : U_p ⊆ D0 ∩ {y | 0 < f_T y} := fun y hy => by
          have hy1 := hball hy
          exact ⟨⟨⟨hy1.1.1, le_of_lt hy1.2⟩, fun hCm => hy1.1.2 (hCm_sub_Km hCm)⟩, hy1.2⟩
        have hD0_eq : U_p ∩ D0 = U_p :=
          Set.inter_eq_left.mpr fun y hy => (hUp_sub hy).1
        have hWp_eq : U_p ∩ D0 ∩ {y | 0 < f_T y} = U_p := by
          rw [hD0_eq]; exact Set.inter_eq_left.mpr fun y hy => (hUp_sub hy).2
        have hpc : IsPathConnected U_p := (convex_ball p r).isPathConnected ⟨p, hpU⟩
        refine ⟨U_p, Metric.isOpen_ball, hpU, ?_, ?_, ?_, ?_⟩
        · rwa [hD0_eq]
        · rw [hWp_eq]; exact ⟨p, hpU⟩
        · rwa [hWp_eq]
        · rw [hWp_eq]; exact subset_closure hpU
  -- Step 2: For any `q₀ ∈ D0` and `D = connectedComponentIn D0 q₀`, prove `IsPathConnected (D ∩ {0 < f_T})`
  intro q₀ hq₀
  let D : Set Vec3 := connectedComponentIn D0 q₀
  have hD_sub_D0 : D ⊆ D0 := connectedComponentIn_subset D0 q₀
  have hq₀_D : q₀ ∈ D := mem_connectedComponentIn hq₀
  have hD_conn : IsConnected D := ⟨⟨q₀, hq₀_D⟩, isPreconnected_connectedComponentIn⟩
  choose U_fn hU_open hU_mem hUD0_pc hW_ne hW_pc hW_cl using fun (p : Vec3) (hp : p ∈ D0) =>
    hex_chart p hp
  have hUD0_sub_D : ∀ p (hp : p ∈ D), U_fn p (hD_sub_D0 hp) ∩ D0 ⊆ D := by
    intro p hp y hy
    change y ∈ connectedComponentIn D0 q₀
    rw [connectedComponentIn_eq hp]
    exact (hUD0_pc p (hD_sub_D0 hp)).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨hU_mem p (hD_sub_D0 hp), hD_sub_D0 hp⟩ Set.inter_subset_right hy
  let D_pos : Set Vec3 := D ∩ {q ∈ S.Q | 0 < f_T q}
  have hW_sub_Dpos : ∀ p (hp : p ∈ D),
      U_fn p (hD_sub_D0 hp) ∩ D0 ∩ {y | 0 < f_T y} ⊆ D_pos := by
    intro p hp y ⟨hyUD0, hy_pos⟩
    have hyD : y ∈ D := hUD0_sub_D p hp hyUD0
    exact ⟨hyD, (hD_sub_D0 hyD).1.1, hy_pos⟩
  obtain ⟨a, ha_Wq₀⟩ := hW_ne q₀ hq₀
  have ha_Dpos : a ∈ D_pos := hW_sub_Dpos q₀ hq₀_D ha_Wq₀
  let P_a : Set Vec3 := {y ∈ D_pos | JoinedIn D_pos a y}
  let E_t : Set Vec3 :=
    {p | ∃ hp : p ∈ D, U_fn p (hD_sub_D0 hp) ∩ D0 ∩ {y | 0 < f_T y} ⊆ P_a}
  have hEt_sub_D : E_t ⊆ D := fun _ ⟨hp, _⟩ => hp
  have ha_Et : a ∈ E_t := by
    have haD : a ∈ D := ha_Dpos.1
    refine ⟨haD, ?_⟩
    intro y hy_Wa
    have hy_Dpos : y ∈ D_pos := hW_sub_Dpos a haD hy_Wa
    have ha_Wa : a ∈ U_fn a (hD_sub_D0 haD) ∩ D0 ∩ {z | 0 < f_T z} :=
      ⟨⟨hU_mem a (hD_sub_D0 haD), hD_sub_D0 haD⟩, ha_Dpos.2.2⟩
    have hjoin_Wa : JoinedIn (U_fn a (hD_sub_D0 haD) ∩ D0 ∩ {z | 0 < f_T z}) a y :=
      (hW_pc a (hD_sub_D0 haD)).joinedIn a ha_Wa y hy_Wa
    exact ⟨hy_Dpos, hjoin_Wa.mono (hW_sub_Dpos a haD)⟩
  have hEt_open_rel : ∀ p (hp : p ∈ E_t),
      U_fn p (hD_sub_D0 hp.1) ∩ D ⊆ E_t := by
    intro p ⟨hpD, hp_sub⟩ q ⟨hq_Up, hqD⟩
    refine ⟨hqD, ?_⟩
    have hq_cl := hW_cl q (hD_sub_D0 hqD)
    obtain ⟨z, hz_Up, hz_Wq⟩ :=
      mem_closure_iff.mp hq_cl (U_fn p (hD_sub_D0 hpD)) (hU_open p (hD_sub_D0 hpD)) hq_Up
    have hz_Wp : z ∈ U_fn p (hD_sub_D0 hpD) ∩ D0 ∩ {y | 0 < f_T y} :=
      ⟨⟨hz_Up, hz_Wq.1.2⟩, hz_Wq.2⟩
    have hz_Pa : z ∈ P_a := hp_sub hz_Wp
    intro y hy_Wq
    have hy_Dpos : y ∈ D_pos := hW_sub_Dpos q hqD hy_Wq
    have hzy : JoinedIn D_pos z y :=
      ((hW_pc q (hD_sub_D0 hqD)).joinedIn z hz_Wq y hy_Wq).mono (hW_sub_Dpos q hqD)
    exact ⟨hy_Dpos, hz_Pa.2.trans hzy⟩
  have hEt_closed_rel : ∀ p (hpD : p ∈ D), p ∉ E_t →
      U_fn p (hD_sub_D0 hpD) ∩ D ⊆ D \ E_t := by
    intro p hpD hp_not q ⟨hq_Up, hqD⟩
    refine ⟨hqD, fun ⟨_, hq_sub⟩ => hp_not ⟨hpD, ?_⟩⟩
    have hq_cl := hW_cl q (hD_sub_D0 hqD)
    obtain ⟨z, hz_Up, hz_Wq⟩ :=
      mem_closure_iff.mp hq_cl (U_fn p (hD_sub_D0 hpD)) (hU_open p (hD_sub_D0 hpD)) hq_Up
    have hz_Wp : z ∈ U_fn p (hD_sub_D0 hpD) ∩ D0 ∩ {y | 0 < f_T y} :=
      ⟨⟨hz_Up, hz_Wq.1.2⟩, hz_Wq.2⟩
    have hz_Pa : z ∈ P_a := hq_sub hz_Wq
    intro y hy_Wp
    have hy_Dpos : y ∈ D_pos := hW_sub_Dpos p hpD hy_Wp
    have hzy : JoinedIn D_pos z y :=
      ((hW_pc p (hD_sub_D0 hpD)).joinedIn z hz_Wp y hy_Wp).mono (hW_sub_Dpos p hpD)
    exact ⟨hy_Dpos, hz_Pa.2.trans hzy⟩
  have hD_eq_Et : D ⊆ E_t := by
    let O₁ : Set Vec3 := {w | ∃ (p : Vec3) (hp : p ∈ E_t), w ∈ U_fn p (hD_sub_D0 hp.1)}
    let O₂ : Set Vec3 := {w | ∃ (p : Vec3) (hpD : p ∈ D), p ∉ E_t ∧ w ∈ U_fn p (hD_sub_D0 hpD)}
    have hO₁_open : IsOpen O₁ := isOpen_iff_forall_mem_open.mpr fun _ ⟨p, hp, hwp⟩ =>
      ⟨U_fn p (hD_sub_D0 hp.1), fun _ hz => ⟨p, hp, hz⟩, hU_open p (hD_sub_D0 hp.1), hwp⟩
    have hO₂_open : IsOpen O₂ := isOpen_iff_forall_mem_open.mpr fun _ ⟨p, hpD, hpn, hwp⟩ =>
      ⟨U_fn p (hD_sub_D0 hpD), fun _ hz => ⟨p, hpD, hpn, hz⟩, hU_open p (hD_sub_D0 hpD), hwp⟩
    have hcov : D ⊆ O₁ ∪ O₂ := by
      intro p hpD
      by_cases hpEt : p ∈ E_t
      · exact Or.inl ⟨p, hpEt, hU_mem p (hD_sub_D0 hpD)⟩
      · exact Or.inr ⟨p, hpD, hpEt, hU_mem p (hD_sub_D0 hpD)⟩
    have hO₁_ne : (D ∩ O₁).Nonempty :=
      ⟨a, ha_Dpos.1, ⟨a, ha_Et, hU_mem a (hD_sub_D0 ha_Dpos.1)⟩⟩
    intro p hpD
    by_contra hp_not
    have hO₂_ne : (D ∩ O₂).Nonempty :=
      ⟨p, hpD, ⟨p, hpD, hp_not, hU_mem p (hD_sub_D0 hpD)⟩⟩
    obtain ⟨w, hwD, hw1, hw2⟩ := hD_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hcov hO₁_ne hO₂_ne
    rcases hw1 with ⟨p₁, hp₁, hwp₁⟩
    rcases hw2 with ⟨p₂, hp₂D, hp₂n, hwp₂⟩
    have hw_Et : w ∈ E_t := hEt_open_rel p₁ hp₁ ⟨hwp₁, hwD⟩
    have hw_not : w ∈ D \ E_t := hEt_closed_rel p₂ hp₂D hp₂n ⟨hwp₂, hwD⟩
    exact hw_not.2 hw_Et
  have hDpos_pc : IsPathConnected D_pos := by
    refine ⟨a, ha_Dpos, fun y hy => ?_⟩
    have hy_Et : y ∈ E_t := hD_eq_Et hy.1
    rcases hy_Et with ⟨hyD, hy_sub⟩
    have hy_Wy : y ∈ U_fn y (hD_sub_D0 hyD) ∩ D0 ∩ {z | 0 < f_T z} :=
      ⟨⟨hU_mem y (hD_sub_D0 hyD), hD_sub_D0 hyD⟩, hy.2.2⟩
    exact (hy_sub hy_Wy).2
  -- Step 3: Prove `(D ∩ K_minus).Nonempty` via twist-potential maximum on `frontier D`
  have hD_closed : IsClosed D := by
    -- `connectedComponentIn D0 q₀` is closed in closed `D0` (`D = closure D ∩ D0`, and `closure D ⊆ closure D0 = D0`)
    have hcl_sub_D0 : closure D ⊆ D0 :=
      closure_minimal hD_sub_D0 hD0_compact.isClosed
    have hcl_conn : IsPreconnected (closure D) := hD_conn.isPreconnected.closure
    have hcl_sub_D : closure D ⊆ D :=
      hcl_conn.subset_connectedComponentIn (subset_closure hq₀_D) hcl_sub_D0
    exact isClosed_of_closure_subset hcl_sub_D
  have hD_compact : IsCompact D :=
    hD0_compact.of_isClosed_subset hD_closed hD_sub_D0
  have hD_meets_Km : (D ∩ K_minus).Nonempty := by
    by_contra hdisj_Km
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_Km
    have hnot_Km : ∀ y ∈ D, y ∉ K_minus := fun y hyD hyKm =>
      Set.eq_empty_iff_forall_notMem.mp hdisj_Km y ⟨hyD, hyKm⟩
    -- `frontier D` is nonempty and compact, and `frontier D ⊆ D ∩ {f_T = 0}`
    have hfr_sub_D : frontier D ⊆ D := by
      rw [frontier, hD_closed.closure_eq]
      exact Set.sdiff_subset
    have hfr_compact : IsCompact (frontier D) :=
      hD_compact.of_isClosed_subset isClosed_frontier hfr_sub_D
    have hfr_ne : (frontier D).Nonempty := by
      by_contra hfr_empty
      rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
      have hD_open : IsOpen D := by
        have hsub_int : D ⊆ interior D := by
          intro y hyD
          by_contra hy_not_int
          have hy_fr : y ∈ frontier D := ⟨subset_closure hyD, hy_not_int⟩
          rw [hfr_empty] at hy_fr; exact hy_fr
        rw [← interior_eq_iff_isOpen]
        exact Set.Subset.antisymm interior_subset hsub_int
      obtain ⟨R_b, hR_b⟩ := hD_compact.isBounded.subset_closedBall (0 : Vec3)
      let z_out : Vec3 := ![(max R_b 0 + 1), 0, 0]
      have hz_not_D : z_out ∉ D := by
        intro hzD
        have hzB := Metric.mem_closedBall.mp (hR_b hzD)
        rw [dist_zero_right] at hzB
        have h0_le : ‖z_out 0‖ ≤ ‖z_out‖ := norm_le_pi_norm z_out 0
        have hz0_val : ‖z_out 0‖ = max R_b 0 + 1 := by
          dsimp [z_out]
          exact abs_of_pos (by positivity)
        rw [hz0_val] at h0_le
        linarith [le_max_left R_b 0]
      obtain ⟨w, _, hwD, hwnD⟩ :=
        isPreconnected_univ D Dᶜ hD_open hD_closed.isOpen_compl
          (fun x _ => Classical.em (x ∈ D)) ⟨q₀, trivial, hq₀_D⟩ ⟨z_out, trivial, hz_not_D⟩
      exact hwnD hwD
    have hfr_f0 : ∀ p ∈ frontier D, f_T p = 0 := by
      intro p hp_fr
      have hpD : p ∈ D := hfr_sub_D hp_fr
      have hp_ge0 : 0 ≤ f_T p := (hD_sub_D0 hpD).1.2
      rcases eq_or_lt_of_le hp_ge0 with hf0 | hf_pos
      · exact hf0.symm
      · exfalso
        have hp_Ω₀ : p ∈ S.Q \ K_minus := ⟨(hD_sub_D0 hpD).1.1, hnot_Km p hpD⟩
        let Ω₁ : Set Vec3 := {y ∈ S.Q \ K_minus | 0 < f_T y}
        have hΩ₁_open : IsOpen Ω₁ :=
          (hf_T_cd.continuousOn.mono fun _ hy => S.Q_sub_Ω₃ hy.1).isOpen_inter_preimage
            (S.isOpen_Q.sdiff hK_minus_closed) (isOpen_lt continuous_const continuous_id)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ₁_open p ⟨hp_Ω₀, hf_pos⟩
        have hball_D0 : Metric.ball p r ⊆ D0 := fun y hy => by
          have hy1 := hball hy
          exact ⟨⟨hy1.1.1, le_of_lt hy1.2⟩, fun hCm => hy1.1.2 (hCm_sub_Km hCm)⟩
        have hball_D : Metric.ball p r ⊆ D := by
          dsimp only [D]
          rw [connectedComponentIn_eq hpD]
          exact ((convex_ball p r).isPathConnected
            ⟨p, Metric.mem_ball_self hr⟩).isConnected.isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hr) hball_D0
        have hp_int : p ∈ interior D :=
          mem_interior.mpr ⟨Metric.ball p r, hball_D, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
        exact hp_fr.2 hp_int
    obtain ⟨ψ₃, hψ_cd, hψ_hd, _, _⟩ := S.exists_global_twist_potential
    have hψ_cont_fr : ContinuousOn ψ₃ (frontier D) :=
      hψ_cd.continuousOn.mono fun y hy => S.Q_sub_Ω₃ (hD_sub_D0 (hfr_sub_D hy)).1.1
    obtain ⟨p_max, hp_max_fr, hp_max_ge⟩ := hfr_compact.exists_isMaxOn hfr_ne hψ_cont_fr
    have hp_max_D : p_max ∈ D := hfr_sub_D hp_max_fr
    have hp_max_D0 : p_max ∈ D0 := hD_sub_D0 hp_max_D
    have hp_max_f0 : f_T p_max = 0 := hfr_f0 p_max hp_max_fr
    let V_max : Set Vec3 := U_fn p_max hp_max_D0 \ K_minus
    have hV_open : IsOpen V_max := (hU_open p_max hp_max_D0).sdiff hK_minus_closed
    have hp_max_V : p_max ∈ V_max := ⟨hU_mem p_max hp_max_D0, hnot_Km p_max hp_max_D⟩
    obtain ⟨⟨q', ⟨hq'_V, hq'_Q⟩, hq'_f0, hψ_lt⟩, _⟩ :=
      S.twist_potential_no_local_max_on_ergosurface3 hψ_hd hp_max_D0.1.1 hp_max_f0
        hV_open hp_max_V
    have hq'_D0 : q' ∈ D0 :=
      ⟨⟨hq'_Q, le_of_eq hq'_f0.symm⟩, fun hCm => hq'_V.2 (hCm_sub_Km hCm)⟩
    have hq'_D : q' ∈ D := hUD0_sub_D p_max hp_max_D ⟨hq'_V.1, hq'_D0⟩
    -- Moreover `q' ∉ interior D` because `f_T q' = 0` and `fderiv ℝ f_T q' ≠ 0`
    have hq'_not_int : q' ∉ interior D := by
      intro hq'_int
      obtain ⟨W_i, hWi_sub_D, hWi_open, hq'_Wi⟩ := mem_interior.mp hq'_int
      have hWiQ_open : IsOpen (W_i ∩ S.Q) := hWi_open.inter S.isOpen_Q
      have hfq'_ne : fderiv ℝ f_T q' ≠ 0 := hf_T_grad_ne q' hq'_Q hq'_f0
      obtain ⟨U_q, r_q, F_q, G_q, hr_q, _, _, hUq_sub, _, _, _, hGq_maps, _, hFGq, _, _, hcq⟩ :=
        exists_one_func_local_diffeo3 hWiQ_open ⟨hq'_Wi, hq'_Q⟩
          (hf_T_cd.mono fun _ hy => S.Q_sub_Ω₃ hy.2) hq'_f0 hfq'_ne
      let z_neg : Vec3 := ![-(r_q / 2), 0, 0]
      have hz_neg_B : z_neg ∈ Metric.ball (0 : Vec3) r_q := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_q]
        intro k
        fin_cases k <;> simp only [z_neg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs]
        · rw [abs_neg, abs_of_pos (half_pos hr_q)]; linarith
        · simpa using hr_q
        · simpa using hr_q
      have hy_neg_U : G_q z_neg ∈ U_q := hGq_maps hz_neg_B
      have hy_neg_D : G_q z_neg ∈ D := hWi_sub_D (hUq_sub hy_neg_U).1
      have hy_neg_ge0 : 0 ≤ f_T (G_q z_neg) := (hD_sub_D0 hy_neg_D).1.2
      have hval := hcq (G_q z_neg) hy_neg_U
      rw [hFGq z_neg hz_neg_B] at hval
      dsimp [z_neg] at hval
      linarith
    have hq'_fr : q' ∈ frontier D := ⟨subset_closure hq'_D, hq'_not_int⟩
    have hle : ψ₃ q' ≤ ψ₃ p_max := hp_max_ge hq'_fr
    linarith
  -- Step 4: Any `p ∈ D ∩ K_minus` lies in open `C_plus` and in `closure (W_fn p) ⊆ closure D_pos`
  obtain ⟨p_c, hp_c_D, hp_c_Km⟩ := hD_meets_Km
  have hp_c_D0 : p_c ∈ D0 := hD_sub_D0 hp_c_D
  have hp_c_Cp : p_c ∈ C_plus :=
    ⟨⟨hp_c_Km.1, lt_of_le_of_lt hp_c_Km.2 hδ_lt⟩, hp_c_D0.1.1⟩
  obtain ⟨y_c, hy_c_Cp, hy_c_Wp⟩ :=
    mem_closure_iff.mp (hW_cl p_c hp_c_D0) C_plus hC_plus_open hp_c_Cp
  exact ⟨hDpos_pc, ⟨y_c, hW_sub_Dpos p_c hp_c_D hy_c_Wp, hy_c_Cp⟩⟩

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
