module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionBoundaryReach4

/-!
# Optical Geodesic Convexity, Orbit Extension Non-Support, and Timelike Photon-Surface Boundary

Formalizes Subsection 4.3 (Lemmas 4.6, 4.7, 4.8, Proposition 4.9, Lemma 4.10, and Proposition 4.2)
of Radu (`arXiv:2609.23872v3`, pages 40–48) for any maximal rotational extension triple
`(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

1. **One-Sided Boundary Kostant Extension, Flow Slice `(S, q_opt)`, Optical Geodesic Convexity,
   and Null-Hessian Comparison** (Lemma 4.6 & `(4.52)–(4.55)`):
   Integrates the `20`-component Kostant transport ODE across a local semiconvex boundary graph
   `Σ = {s = v(x)}`, proves `Z̃`-flow invariance of `U_-` and `Σ`, constructs the `Z̃(q₀)^⊥_h`-tangent
   flow chart `(ϕ, y, s)` and smooth `2D` Riemannian optical metric `q_opt`, establishes local
   `q_opt`-geodesic convexity of `C = {s ≥ v_S(y)}`, and derives the optical/invariant null-Hessian
   identities `(3.15)–(3.18)` and `(4.55)`.
2. **Line-Cone Pinch Non-Support, `2D`-Cone Quadratic Support, and Global Boundary Non-Support**
   (Lemmas 4.7, 4.8, and Proposition 4.9):
   Rules out smooth strictly `T`-null-convex support at line-cone boundary points, constructs
   quadratic strictly `T`-null-convex supporting functions whenever `dim N_H(p) = 2`, and proves
   that for a maximal triple `(H, Z, Φ) ∈ ℱ`, no point `p ∈ ∂H ∩ S.openErgoregion3` admits a smooth
   strictly `T`-null-convex supporting hypersurface.
3. **Optical Geodesic Barrier Rigidity and Smooth Timelike Photon-Surface Boundary**
   (Lemma 4.10 and Proposition 4.2):
   Forces every local boundary graph of `∂H ∩ S.openErgoregion3` to coincide with a smooth
   `q_opt`-geodesic (`κ_opt ≡ 0`), collapses line-cone slabs (`a = b`) via double `h`-null
   exponential sweeps, and proves that `∂H ∩ S.openErgoregion3` is locally a single smooth
   `h`-timelike photon surface containing all ambient `h`-null geodesics tangent to it.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1A. `3D` diffeomorphism pullback of Christoffel symbols & Hessians and `2D` optical calculus -/

/-- `3 × 3` Jacobian matrix `J_{i a}(z) = ∂_a Ψ_i(z)` of a map `Ψ : ℝ³ → ℝ³`. -/
def jacMatrix3 (Ψ : Vec3 → Vec3) (z : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i a => pderiv3 a (fun w => Ψ w i) z

/-- Pullback `(Ψ^* h)_z = J(z)ᵀ h(Ψ z) J(z)` of a `3D` symmetric `(0, 2)` tensor field `h`. -/
def pullbackMetric3 (h : Sym2Field3) (Ψ : Vec3 → Vec3) : Sym2Field3 :=
  fun z => (jacMatrix3 Ψ z).transpose * h (Ψ z) * jacMatrix3 Ψ z

lemma pderiv3_comm (a b : Fin 3) {f : Vec3 → ℝ} {z : Vec3} (hf : ContDiffAt ℝ 2 f z) :
    pderiv3 a (pderiv3 b f) z = pderiv3 b (pderiv3 a f) z := by
  unfold pderiv3
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have ev_eq : ∀ c d : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ f y (basisVec3 d)) z (basisVec3 c) =
        fderiv ℝ (fderiv ℝ f) z (basisVec3 c) (basisVec3 d) := by
    intro c d
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 d)
    have hd : HasFDerivAt (fun y => ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      ev.hasFDerivAt.comp z hfd_d.hasFDerivAt
    change fderiv ℝ (fun y => ev (fderiv ℝ f y)) z (basisVec3 c) = _
    rw [hd.fderiv]; rfl
  rw [ev_eq a b, ev_eq b a]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (basisVec3 a) (basisVec3 b)

lemma pderiv3_comp_vec3 {F : Vec3 → ℝ} {Ψ : Vec3 → Vec3} {z : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ z)) (hΨ : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ w i) z)
    (a : Fin 3) :
    pderiv3 a (fun w => F (Ψ w)) z =
      ∑ i : Fin 3, jacMatrix3 Ψ z i a * pderiv3 i F (Ψ z) := by
  have hΨ_tot : DifferentiableAt ℝ Ψ z := differentiableAt_pi.mpr hΨ
  have hcomp : fderiv ℝ (F ∘ Ψ) z = (fderiv ℝ F (Ψ z)).comp (fderiv ℝ Ψ z) :=
    fderiv_comp z hF hΨ_tot
  change fderiv ℝ (F ∘ Ψ) z (basisVec3 a) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv3 F (Ψ z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (fderiv ℝ Ψ z (basisVec3 a)) i = pderiv3 a (fun w => Ψ w i) z := by
    let pr : Vec3 →L[ℝ] ℝ := coordCLM3 i
    have hd : HasFDerivAt (fun w => pr (Ψ w)) (pr.comp (fderiv ℝ Ψ z)) z :=
      pr.hasFDerivAt.comp z hΨ_tot.hasFDerivAt
    unfold pderiv3
    change pr (fderiv ℝ Ψ z (basisVec3 a)) = fderiv ℝ (fun w => pr (Ψ w)) z (basisVec3 a)
    rw [hd.fderiv]; rfl
  rw [hpi]; rfl

lemma contDiffOn_jacMatrix3 {Ψ : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hΨ : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Ψ w i) U) (i a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacMatrix3 Ψ z i a) U :=
  contDiffOn_pderiv3_top a hU (hΨ i)

/-- Christoffel transformation law under a `C²` local diffeomorphism `Ψ : ℝ³ → ℝ³`:
`∑_d J_{m d}(z) Γ(Ψ^* h)^d_{a b}(z) = ∂_a ∂_b Ψ_m(z) + ∑_{i, j} Γ(h)^m_{i j}(Ψ z) J_{i a}(z) J_{j b}(z)`. -/
lemma christoffel3_pullbackMetric3_mulVec
    {h : Sym2Field3} {Ψ : Vec3 → Vec3} {U_z U_q : Set Vec3}
    (hU_z : IsOpen U_z) (hU_q : IsOpen U_q)
    (hmaps : MapsTo Ψ U_z U_q)
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hh_symm : ∀ q ∈ U_q, (h q).IsSymm)
    (hh_det : ∀ q ∈ U_q, IsUnit (h q).det)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U_z)
    {z : Vec3} (hz : z ∈ U_z) (hJ : IsUnit (jacMatrix3 Ψ z).det)
    (m a b : Fin 3) :
    ∑ d : Fin 3, jacMatrix3 Ψ z m d * christoffel3 (pullbackMetric3 h Ψ) z d a b =
      pderiv3 a (pderiv3 b (fun w => Ψ w m)) z +
        ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 h (Ψ z) m i j * jacMatrix3 Ψ z i a * jacMatrix3 Ψ z j b := by
  let q : Vec3 := Ψ z
  have hq : q ∈ U_q := hmaps hz
  let J := jacMatrix3 Ψ
  let h_P := pullbackMetric3 h Ψ
  have hΨ_diff : ∀ w ∈ U_z, ∀ i : Fin 3, DifferentiableAt ℝ (fun y => Ψ y i) w := fun w hw i =>
    (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_diff : ∀ i c : Fin 3, DifferentiableAt ℝ (fun y => J y i c) z := fun i c =>
    (((contDiffOn_jacMatrix3 hU_z hΨ_cd i c).contDiffAt (hU_z.mem_nhds hz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hh_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => h y i j) q := fun i j =>
    (((hh_cd i j).contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hhp_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => h (Ψ y) i j) z := fun i j =>
    (hh_diff i j).comp z (differentiableAt_pi.mpr (hΨ_diff z hz))
  have hJ_comm : ∀ i c d : Fin 3,
      pderiv3 c (fun y => J y i d) z = pderiv3 d (fun y => J y i c) z := by
    intro i c d
    exact pderiv3_comm c d (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp))
  have hp_hP : ∀ c d e : Fin 3,
      pderiv3 c (fun y => h_P y d e) z =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 c (fun y => J y i d) z * h q i j * J z j e +
           J z i d * (∑ k : Fin 3, J z k c * pderiv3 k (fun x => h x i j) q) * J z j e +
           J z i d * h q i j * pderiv3 c (fun y => J y j e) z) := by
    intro c d e
    have hrew : (fun y => h_P y d e) =
        fun y => ∑ i : Fin 3, ∑ j : Fin 3, (J y i d * h (Ψ y) i j) * J y j e := by
      ext y; dsimp [h_P, pullbackMetric3]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hrew, pderiv3_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv3_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv3_mul ((hJ_diff i d).fun_mul (hhp_diff i j)) (hJ_diff j e) c,
            pderiv3_mul (hJ_diff i d) (hhp_diff i j) c,
            pderiv3_comp_vec3 (hh_diff i j) (hΨ_diff z hz) c]
        dsimp [q, J]; ring
      · intro j _; exact ((hJ_diff i d).fun_mul (hhp_diff i j)).fun_mul (hJ_diff j e)
    · intro i _; exact DifferentiableAt.fun_sum fun j _ =>
        ((hJ_diff i d).fun_mul (hhp_diff i j)).fun_mul (hJ_diff j e)
  have hsym_q : ∀ i j : Fin 3, h q j i = h q i j := fun i j => by
    have := congr_fun (congr_fun (hh_symm q hq) i) j
    simpa [Matrix.transpose_apply] using this
  -- Koszul combination `½ (∂_a (h_P)_{b c} + ∂_b (h_P)_{a c} - ∂_c (h_P)_{a b})`
  have hkoszul : ∀ c : Fin 3,
      (1 / 2 : ℝ) * (pderiv3 a (fun y => h_P y b c) z +
                     pderiv3 b (fun y => h_P y a c) z -
                     pderiv3 c (fun y => h_P y a b) z) =
        ∑ l : Fin 3, J z l c *
          ((∑ k : Fin 3, h q l k * pderiv3 a (fun y => J y k b) z) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
             J z i a * J z j b *
               (pderiv3 i (fun x => h x j l) q +
                pderiv3 j (fun x => h x i l) q -
                pderiv3 l (fun x => h x i j) q)) := by
    intro c
    rw [hp_hP a b c, hp_hP b a c, hp_hP c a b]
    have hc1 : ∀ i : Fin 3, pderiv3 c (fun y => J y i a) z = pderiv3 a (fun y => J y i c) z :=
      fun i => hJ_comm i c a
    have hc2 : ∀ i : Fin 3, pderiv3 c (fun y => J y i b) z = pderiv3 b (fun y => J y i c) z :=
      fun i => hJ_comm i c b
    have hc3 : ∀ i : Fin 3, pderiv3 b (fun y => J y i a) z = pderiv3 a (fun y => J y i b) z :=
      fun i => hJ_comm i b a
    simp only [Fin.sum_univ_three]
    simp only [hc1, hc2, hc3, hsym_q]
    ring
  -- Inverse matrix identity `J z * (h_P z)⁻¹ * (J z)ᵀ * h q = 1`
  have hhP_eq : h_P z = (J z).transpose * h q * J z := rfl
  have hJt_unit : IsUnit (J z).transpose.det := by rw [Matrix.det_transpose]; exact hJ
  have hhP_unit : IsUnit (h_P z).det := by
    rw [hhP_eq, Matrix.det_mul, Matrix.det_mul]
    exact (hJt_unit.mul (hh_det q hq)).mul hJ
  have hmat_id : J z * (h_P z)⁻¹ * (J z).transpose * h q = 1 := by
    have hinv_P : (h_P z)⁻¹ = (J z)⁻¹ * (h q)⁻¹ * ((J z).transpose)⁻¹ := by
      rw [hhP_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hinv_P]
    calc
      J z * ((J z)⁻¹ * (h q)⁻¹ * ((J z).transpose)⁻¹) * (J z).transpose * h q
          = (J z * (J z)⁻¹) * (h q)⁻¹ * (((J z).transpose)⁻¹ * (J z).transpose) * h q := by
            simp only [Matrix.mul_assoc]
      _ = (h q)⁻¹ * h q := by
            rw [Matrix.mul_nonsing_inv (J z) hJ,
                Matrix.nonsing_inv_mul (J z).transpose hJt_unit]
            simp
      _ = 1 := Matrix.nonsing_inv_mul (h q) (hh_det q hq)
  have hmat_ginv : J z * (h_P z)⁻¹ * (J z).transpose = (h q)⁻¹ := by
    calc
      J z * (h_P z)⁻¹ * (J z).transpose
          = (J z * (h_P z)⁻¹ * (J z).transpose * h q) * (h q)⁻¹ := by
            rw [Matrix.mul_assoc (J z * (h_P z)⁻¹ * (J z).transpose),
                Matrix.mul_nonsing_inv (h q) (hh_det q hq), Matrix.mul_one]
      _ = (h q)⁻¹ := by rw [hmat_id, Matrix.one_mul]
  -- Contract `christoffel3 h_P z d a b` with `J z m d`
  calc
    ∑ d : Fin 3, J z m d * christoffel3 h_P z d a b
        = ∑ d : Fin 3, J z m d * ∑ c : Fin 3, (h_P z)⁻¹ d c *
            ((1 / 2 : ℝ) * (pderiv3 a (fun y => h_P y b c) z +
                            pderiv3 b (fun y => h_P y a c) z -
                            pderiv3 c (fun y => h_P y a b) z)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold christoffel3; rw [Finset.mul_sum]; ring_nf
    _ = ∑ l : Fin 3, ((J z * (h_P z)⁻¹ * (J z).transpose) m l) *
          ((∑ k : Fin 3, h q l k * pderiv3 a (fun y => J y k b) z) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
             J z i a * J z j b *
               (pderiv3 i (fun x => h x j l) q +
                pderiv3 j (fun x => h x i l) q -
                pderiv3 l (fun x => h x i j) q)) := by
          simp_rw [hkoszul]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          ring
    _ = (∑ k : Fin 3, ((J z * (h_P z)⁻¹ * (J z).transpose * h q) m k) *
          pderiv3 a (fun y => J y k b) z) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((1 / 2 : ℝ) * ∑ l : Fin 3, (h q)⁻¹ m l *
            (pderiv3 i (fun x => h x j l) q +
             pderiv3 j (fun x => h x i l) q -
             pderiv3 l (fun x => h x i j) q)) * J z i a * J z j b := by
          conv_lhs =>
            arg 2; ext l
            rw [mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
          · simp_rw [hmat_ginv]
            simp only [Fin.sum_univ_three]; ring
    _ = pderiv3 a (pderiv3 b (fun w => Ψ w m)) z +
        ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h q m i j * J z i a * J z j b := by
          rw [hmat_id]
          congr 1
          simp [Matrix.one_apply, J, jacMatrix3]

/-- Diffeomorphism invariance of the `3D` covariant Hessian:
`covHessian3 (Ψ^* h) (F ∘ Ψ) z u v = covHessian3 h F (Ψ z) (J(z) u) (J(z) v)`. -/
lemma covHessian3_pullbackMetric3_eq
    {h : Sym2Field3} {Ψ : Vec3 → Vec3} {U_z U_q : Set Vec3}
    (hU_z : IsOpen U_z) (hU_q : IsOpen U_q)
    (hmaps : MapsTo Ψ U_z U_q)
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hh_symm : ∀ q ∈ U_q, (h q).IsSymm)
    (hh_det : ∀ q ∈ U_q, IsUnit (h q).det)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U_z)
    {z : Vec3} (hz : z ∈ U_z) (hJ : IsUnit (jacMatrix3 Ψ z).det)
    {F : Vec3 → ℝ} (hF : ContDiffAt ℝ 2 F (Ψ z)) (u v : Vec3) :
    covHessian3 (pullbackMetric3 h Ψ) (fun w => F (Ψ w)) z u v =
      covHessian3 h F (Ψ z) ((jacMatrix3 Ψ z).mulVec u) ((jacMatrix3 Ψ z).mulVec v) := by
  let q : Vec3 := Ψ z
  let J := jacMatrix3 Ψ
  have hF_cd1 : ContDiffAt ℝ 1 F q := hF.of_le one_le_two
  have hpF_diff : ∀ i : Fin 3, DifferentiableAt ℝ (pderiv3 i F) q := by
    intro i
    let evi : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)
    exact (evi.contDiff.contDiffAt.comp q
      (hF.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hev_F_diff : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ F x := by
    filter_upwards [hF_cd1.eventually (by simp)] with x hx
    exact hx.differentiableAt one_ne_zero
  have hΨ_cont : ContinuousAt Ψ z :=
    continuousAt_pi.mpr fun i => ((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).continuousAt
  have hev_Ψ_diff : ∀ᶠ w in 𝓝 z, ∀ i : Fin 3, DifferentiableAt ℝ (fun y => Ψ y i) w := by
    filter_upwards [hU_z.mem_nhds hz] with w hw i
    exact (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
  have hp1_ev : ∀ b : Fin 3,
      pderiv3 b (fun w => F (Ψ w)) =ᶠ[𝓝 z]
        fun w => ∑ j : Fin 3, J w j b * pderiv3 j F (Ψ w) := by
    intro b
    filter_upwards [hΨ_cont.preimage_mem_nhds hev_F_diff, hev_Ψ_diff] with w hwF hwΨ
    exact pderiv3_comp_vec3 hwF hwΨ b
  have hJ_diff : ∀ j b : Fin 3, DifferentiableAt ℝ (fun w => J w j b) z := fun j b =>
    (((contDiffOn_jacMatrix3 hU_z hΨ_cd j b).contDiffAt (hU_z.mem_nhds hz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpFΨ_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w => pderiv3 j F (Ψ w)) z := fun j =>
    (hpF_diff j).comp z (differentiableAt_pi.mpr fun i =>
      (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
  have hp2 : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (fun w => F (Ψ w))) z =
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j F) q * J z i a * J z j b) +
        (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun w => Ψ w m)) z * pderiv3 m F q) := by
    intro a b
    rw [pderiv3_eq_of_eventuallyEq (hp1_ev b), pderiv3_sum]
    · have hterm : ∀ j : Fin 3,
          pderiv3 a (fun w => J w j b * pderiv3 j F (Ψ w)) z =
            pderiv3 a (pderiv3 b (fun w => Ψ w j)) z * pderiv3 j F q +
            J z j b * ∑ i : Fin 3, J z i a * pderiv3 i (pderiv3 j F) q := by
        intro j
        rw [pderiv3_mul (hJ_diff j b) (hpFΨ_diff j),
            pderiv3_comp_vec3 (hpF_diff j) (fun i =>
              (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)).differentiableAt
                one_ne_zero) a]
        rfl
      simp_rw [hterm]
      simp only [Fin.sum_univ_three]; ring
    · intro j _; exact (hJ_diff j b).mul (hpFΨ_diff j)
  have hp1_z : ∀ d : Fin 3,
      pderiv3 d (fun w => F (Ψ w)) z = ∑ m : Fin 3, J z m d * pderiv3 m F q :=
    fun d => (hp1_ev d).self_of_nhds
  have hchris : ∀ m a b : Fin 3,
      ∑ d : Fin 3, J z m d * christoffel3 (pullbackMetric3 h Ψ) z d a b =
        pderiv3 a (pderiv3 b (fun w => Ψ w m)) z +
          ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h q m i j * J z i a * J z j b :=
    fun m a b => christoffel3_pullbackMetric3_mulVec hU_z hU_q hmaps hh_cd hh_symm hh_det
      hΨ_cd hz hJ m a b
  have hentry : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (fun w => F (Ψ w))) z -
        (∑ d : Fin 3, christoffel3 (pullbackMetric3 h Ψ) z d a b *
          pderiv3 d (fun w => F (Ψ w)) z) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j F) q - ∑ m : Fin 3, christoffel3 h q m i j * pderiv3 m F q) *
            J z i a * J z j b := by
    intro a b
    rw [hp2 a b]
    simp_rw [hp1_z]
    have hswap :
        (∑ d : Fin 3, christoffel3 (pullbackMetric3 h Ψ) z d a b *
          ∑ m : Fin 3, J z m d * pderiv3 m F q) =
        ∑ m : Fin 3, (∑ d : Fin 3, J z m d * christoffel3 (pullbackMetric3 h Ψ) z d a b) *
          pderiv3 m F q := by
      simp only [Fin.sum_univ_three]; ring
    rw [hswap]
    simp_rw [hchris _ a b]
    simp only [Fin.sum_univ_three]; ring
  unfold covHessian3
  simp_rw [hentry]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Diffeomorphism pushforward of `3D` covariant curve acceleration:
if `z : ℝ → ℝ³` has velocity `vz` and second derivative `az` at `t₀`, then `q = Ψ ∘ z` has
velocity `vq = J(z(t₀)) vz` and covariant acceleration `J(z(t₀)) (az + Γ(Ψ^* h)(vz, vz))`. -/
lemma geodAccel3_pushforward_pullbackMetric3
    {h : Sym2Field3} {Ψ : Vec3 → Vec3} {U_z U_q : Set Vec3}
    (hU_z : IsOpen U_z) (hU_q : IsOpen U_q)
    (hmaps : MapsTo Ψ U_z U_q)
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hh_symm : ∀ q ∈ U_q, (h q).IsSymm)
    (hh_det : ∀ q ∈ U_q, IsUnit (h q).det)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U_z)
    {z vz : ℝ → Vec3} {az : Vec3} {t₀ : ℝ}
    (hz₀ : z t₀ ∈ U_z) (hJ : IsUnit (jacMatrix3 Ψ (z t₀)).det)
    (hz_hd : ∀ᶠ t in 𝓝 t₀, ∀ a : Fin 3, HasDerivAt (fun r => z r a) (vz t a) t)
    (hvz_hd : ∀ a : Fin 3, HasDerivAt (fun r => vz r a) (az a) t₀) :
    let vq : ℝ → Vec3 := fun t => (jacMatrix3 Ψ (z t)).mulVec (vz t)
    let aq : Vec3 := fun m =>
      (∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d * az d) +
      (∑ a : Fin 3, ∑ b : Fin 3,
        pderiv3 a (pderiv3 b (fun w => Ψ w m)) (z t₀) * vz t₀ a * vz t₀ b)
    (∀ m : Fin 3, HasDerivAt (fun r => Ψ (z r) m) (vq t₀ m) t₀) ∧
    (∀ m : Fin 3, HasDerivAt (fun r => vq r m) (aq m) t₀) ∧
    (∀ m : Fin 3,
      aq m + ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 h (Ψ (z t₀)) m i j * vq t₀ i * vq t₀ j =
        ∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d *
          (az d + ∑ a : Fin 3, ∑ b : Fin 3,
            christoffel3 (pullbackMetric3 h Ψ) (z t₀) d a b * vz t₀ a * vz t₀ b)) := by
  intro vq aq
  have hz_cont : ContinuousAt z t₀ :=
    continuousAt_pi.mpr fun a => (hz_hd.self_of_nhds a).continuousAt
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · have hΨm_d : DifferentiableAt ℝ (fun w => Ψ w m) (z t₀) :=
      (((hΨ_cd m).contDiffAt (hU_z.mem_nhds hz₀)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hasDerivAt_comp_vec3 hΨm_d (hz_hd.self_of_nhds)).congr_deriv (by
      dsimp [vq, jacMatrix3]; unfold dirDeriv3
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]; ring)
  · have hvq_fn : (fun r => vq r m) =
        fun r => ∑ b : Fin 3, jacMatrix3 Ψ (z r) m b * vz r b := by
      ext r; simp [vq, Matrix.mulVec, dotProduct]
    rw [hvq_fn]
    have hsum_hd : HasDerivAt (fun r => ∑ b : Fin 3, jacMatrix3 Ψ (z r) m b * vz r b)
        (∑ b : Fin 3,
          (dirDeriv3 (fun w => jacMatrix3 Ψ w m b) (z t₀) (vz t₀) * vz t₀ b +
           jacMatrix3 Ψ (z t₀) m b * az b)) t₀ := by
      refine HasDerivAt.fun_sum fun b _ => ?_
      have hJmb_d : DifferentiableAt ℝ (fun w => jacMatrix3 Ψ w m b) (z t₀) :=
        (((contDiffOn_jacMatrix3 hU_z hΨ_cd m b).contDiffAt (hU_z.mem_nhds hz₀)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_comp_vec3 hJmb_d (hz_hd.self_of_nhds)).fun_mul (hvz_hd b)
    refine hsum_hd.congr_deriv ?_
    dsimp [aq, jacMatrix3]; unfold dirDeriv3
    simp only [Fin.sum_univ_three]; ring
  · have hchris : ∀ a b : Fin 3,
        ∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d *
            christoffel3 (pullbackMetric3 h Ψ) (z t₀) d a b =
          pderiv3 a (pderiv3 b (fun w => Ψ w m)) (z t₀) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h (Ψ (z t₀)) m i j *
                jacMatrix3 Ψ (z t₀) i a * jacMatrix3 Ψ (z t₀) j b :=
      fun a b => christoffel3_pullbackMetric3_mulVec hU_z hU_q hmaps hh_cd hh_symm hh_det
        hΨ_cd hz₀ hJ m a b
    have hswap :
        (∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d *
          (az d + ∑ a : Fin 3, ∑ b : Fin 3,
            christoffel3 (pullbackMetric3 h Ψ) (z t₀) d a b * vz t₀ a * vz t₀ b)) =
        (∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d * az d) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          (∑ d : Fin 3, jacMatrix3 Ψ (z t₀) m d *
            christoffel3 (pullbackMetric3 h Ψ) (z t₀) d a b) * vz t₀ a * vz t₀ b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hswap]
    simp_rw [hchris]
    dsimp [aq, vq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- A `2D` covariant `(0, 2)` tensor field on `ℝ²` (`Vec2`). -/
abbrev Sym2Field2 : Type := Vec2 → Matrix (Fin 2) (Fin 2) ℝ

/-- `2D` bilinear pairing `M(u, v) = ∑_{a, b} u_a M_{a b} v_b`. -/
def bilinForm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Vec2) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, u a * M a b * v b

/-- `2D` quadratic form `M(u, u)`. -/
def quadForm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Vec2) : ℝ :=
  bilinForm2 M u u

/-- `2D` Levi-Civita Christoffel symbols `Γ^c_{a b}(p)` of a `2D` metric `q`. -/
def christoffel2 (q : Sym2Field2) (p : Vec2) (c a b : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 2, (q p)⁻¹ c d *
    (pderiv2 a (fun w => q w b d) p +
     pderiv2 b (fun w => q w a d) p -
     pderiv2 d (fun w => q w a b) p)

/-- Closed Euclidean ball `{x ∈ ℝ² | |x - c|² ≤ r²}` on `ℝ²`. -/
def euclidClosedBall2 (c : Vec2) (r : ℝ) : Set Vec2 :=
  {x : Vec2 | euclidSqFin 2 (x - c) ≤ r ^ 2}

lemma isCompact_euclidClosedBall2 (c : Vec2) (r : ℝ) : IsCompact (euclidClosedBall2 c r) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · exact isClosed_le (contDiff_euclidSqFin_sub 2 c).continuous continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + |r|, fun x hx => ?_⟩
    have h1 : ‖x - c‖ ≤ euclidNorm2 (x - c) := norm_pi_le_euclidNorm2 (x - c)
    have h2 : euclidNorm2 (x - c) ≤ |r| := by
      rw [← Real.sqrt_sq_eq_abs r]
      exact Real.sqrt_le_sqrt hx
    calc
      ‖x‖ = ‖c + (x - c)‖ := by congr 1; abel
      _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + |r| := by linarith only [h1, h2]

/-- `2D` covariant Hessian `(∇²g)_p(u, v)` of `g : ℝ² → ℝ` with respect to `q : Sym2Field2`. -/
def covHessian2 (q : Sym2Field2) (g : Vec2 → ℝ) (p u v : Vec2) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    (pderiv2 a (pderiv2 b g) p -
      ∑ c : Fin 2, christoffel2 q p c a b * pderiv2 c g p) * u a * v b

/-- Graph second-derivative right-hand side `G(y, s, m)` for `2D` `q`-geodesic graphs `s = w(y)`
with slope `m = w'(y)`, defined so that
`covHessian2 q (fun p => p 1 - w (p 0)) ![y, w y] ![1, w' y] ![1, w' y] = -(w'' y - G(y, w y, w' y))`. -/
def optGraphGeodRHS (q : Sym2Field2) (y s m : ℝ) : ℝ :=
  let p : Vec2 := ![y, s]
  (-christoffel2 q p 1 0 0) +
  (christoffel2 q p 0 0 0 - 2 * christoffel2 q p 1 0 1) * m +
  (2 * christoffel2 q p 0 0 1 - christoffel2 q p 1 1 1) * m ^ 2 +
  christoffel2 q p 0 1 1 * m ^ 3

/-- Block-diagonal `3D` extension `q ⊕ 1` of a `2D` metric `q : Sym2Field2` on `ℝ² × ℝ`. -/
def blockMetric2To3 (q : Sym2Field2) : Sym2Field3 :=
  fun z =>
    let p := projVec2 z
    Matrix.of
      ![![q p 0 0, q p 0 1, 0],
        ![q p 1 0, q p 1 1, 0],
        ![0, 0, 1]]

lemma blockMetric2To3_det_and_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : IsUnit M.det) :
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, 1]]
    B.det = M.det ∧
    B⁻¹ = Matrix.of ![![M⁻¹ 0 0, M⁻¹ 0 1, 0], ![M⁻¹ 1 0, M⁻¹ 1 1, 0], ![0, 0, 1]] := by
  intro B
  have hBdet : B.det = M.det := by
    simp only [B, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  refine ⟨hBdet, ?_⟩
  let B_inv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![M⁻¹ 0 0, M⁻¹ 0 1, 0], ![M⁻¹ 1 0, M⁻¹ 1 1, 0], ![0, 0, 1]]
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h00 : M 0 0 * M⁻¹ 0 0 + M 0 1 * M⁻¹ 1 0 = 1 := by
    have := congr_fun (congr_fun hM_mul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : M 0 0 * M⁻¹ 0 1 + M 0 1 * M⁻¹ 1 1 = 0 := by
    have := congr_fun (congr_fun hM_mul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : M 1 0 * M⁻¹ 0 0 + M 1 1 * M⁻¹ 1 0 = 0 := by
    have := congr_fun (congr_fun hM_mul 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : M 1 0 * M⁻¹ 0 1 + M 1 1 * M⁻¹ 1 1 = 1 := by
    have := congr_fun (congr_fun hM_mul 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hBB : B * B_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, B_inv, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11]
  exact Matrix.inv_eq_right_inv hBB

lemma pderiv3_comp_projVec2 {f : Vec2 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f (projVec2 z)) :
    pderiv3 0 (fun w => f (projVec2 w)) z = pderiv2 0 f (projVec2 z) ∧
    pderiv3 1 (fun w => f (projVec2 w)) z = pderiv2 1 f (projVec2 z) ∧
    pderiv3 2 (fun w => f (projVec2 w)) z = 0 := by
  let L_pr : Vec3 →L[ℝ] Vec2 :=
    ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.castSucc
  have hpr_pt : ∀ w : Vec3, projVec2 w = L_pr w := by
    intro w; ext a; fin_cases a <;> rfl
  have hpr_eq : (fun w => f (projVec2 w)) = f ∘ L_pr := by
    ext w; dsimp; rw [hpr_pt w]
  have hf' : DifferentiableAt ℝ f (L_pr z) := by rwa [← hpr_pt z]
  have hfd : fderiv ℝ (fun w => f (projVec2 w)) z = (fderiv ℝ f (projVec2 z)).comp L_pr := by
    rw [hpr_eq, fderiv_comp z hf' L_pr.differentiableAt, ← hpr_pt z, L_pr.fderiv]
  have hL0 : L_pr (basisVec3 0) = basisVec2 0 := by
    ext a; fin_cases a <;> rfl
  have hL1 : L_pr (basisVec3 1) = basisVec2 1 := by
    ext a; fin_cases a <;> rfl
  have hL2 : L_pr (basisVec3 2) = 0 := by
    ext a; fin_cases a <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold pderiv3 pderiv2; rw [hfd, ContinuousLinearMap.comp_apply, hL0]
  · unfold pderiv3 pderiv2; rw [hfd, ContinuousLinearMap.comp_apply, hL1]
  · unfold pderiv3; rw [hfd, ContinuousLinearMap.comp_apply, hL2, map_zero]

lemma christoffel3_blockMetric2To3
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂) {q : Sym2Field2}
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p a b) U₂)
    (hq_det : ∀ p ∈ U₂, IsUnit (q p).det)
    {z : Vec3} (hz : projVec2 z ∈ U₂) :
    (∀ i j : Fin 3, christoffel3 (blockMetric2To3 q) z 2 i j = 0) ∧
    (∀ c a b : Fin 2,
      christoffel3 (blockMetric2To3 q) z c.castSucc a.castSucc b.castSucc =
        christoffel2 q (projVec2 z) c a b) := by
  let p := projVec2 z
  obtain ⟨_, hB_inv⟩ := blockMetric2To3_det_and_inv (hq_det p hz)
  have hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => q w a b) p := fun a b =>
    (((hq_cd a b).contDiffAt (hU₂.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hp0 : ∀ a b : Fin 2,
      pderiv3 0 (fun w => q (projVec2 w) a b) z = pderiv2 0 (fun w => q w a b) p :=
    fun a b => (pderiv3_comp_projVec2 (hq_d a b)).1
  have hp1 : ∀ a b : Fin 2,
      pderiv3 1 (fun w => q (projVec2 w) a b) z = pderiv2 1 (fun w => q w a b) p :=
    fun a b => (pderiv3_comp_projVec2 (hq_d a b)).2.1
  have hp2 : ∀ a b : Fin 2,
      pderiv3 2 (fun w => q (projVec2 w) a b) z = 0 :=
    fun a b => (pderiv3_comp_projVec2 (hq_d a b)).2.2
  have hinv_eq : (blockMetric2To3 q z)⁻¹ =
      Matrix.of ![![(q p)⁻¹ 0 0, (q p)⁻¹ 0 1, 0], ![(q p)⁻¹ 1 0, (q p)⁻¹ 1 1, 0], ![0, 0, 1]] :=
    hB_inv
  refine ⟨fun i j => ?_, fun c a b => ?_⟩
  · unfold christoffel3
    rw [hinv_eq]
    fin_cases i <;> fin_cases j <;>
      simp [blockMetric2To3, Fin.sum_univ_three, pderiv3_const, hp2]
  · unfold christoffel3 christoffel2
    rw [hinv_eq]
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp [blockMetric2To3, Fin.sum_univ_three, Fin.sum_univ_two,
        pderiv3_const, hp0, hp1, hp2, p]

/-- **Short `2D` Geodesic Boundary-Value Problem** (induced directly from
`exists_short_metric3_geodesic_bvp` via `blockMetric2To3 q`): for any smooth nondegenerate
symmetric `2D` metric `q` around `0 ∈ U₂`, nearby pairs `p₀, p₁ ∈ euclidBall2 0 r_bvp` are joined
by a smooth `q`-geodesic `c p₀ p₁` on `(-1/4, 5/4)` with quadratic velocity and midpoint bounds. -/
theorem exists_short_metric2_geodesic_bvp
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂) (h0_U₂ : (0 : Vec2) ∈ U₂)
    {q : Sym2Field2}
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p a b) U₂)
    (hq_symm : ∀ p ∈ U₂, (q p).IsSymm)
    (hq_det : ∀ p ∈ U₂, IsUnit (q p).det) :
    ∃ (r_bvp C_bvp : ℝ) (c vc ac : Vec2 → Vec2 → ℝ → Vec2),
      0 < r_bvp ∧ 1 ≤ C_bvp ∧
      euclidClosedBall2 0 (9 * r_bvp) ⊆ U₂ ∧
      ContinuousOn (fun p : Vec2 × Vec2 => vc p.1 p.2 0)
        (euclidBall2 0 r_bvp ×ˢ euclidBall2 0 r_bvp) ∧
      ∀ p₀ ∈ euclidBall2 0 r_bvp, ∀ p₁ ∈ euclidBall2 0 r_bvp,
        ContDiffOn ℝ (⊤ : ℕ∞) (c p₀ p₁) (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c p₀ p₁ u ∈ euclidBall2 0 (9 * r_bvp)) ∧
        c p₀ p₁ 0 = p₀ ∧
        c p₀ p₁ 1 = p₁ ∧
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => c p₀ p₁ r a) (vc p₀ p₁ u a) u) ∧
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => vc p₀ p₁ r a) (ac p₀ p₁ u a) u) ∧
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
          ac p₀ p₁ u d +
            ∑ a : Fin 2, ∑ b : Fin 2,
              christoffel2 q (c p₀ p₁ u) d a b * vc p₀ p₁ u a * vc p₀ p₁ u b = 0) ∧
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
          quadForm2 (q (c p₀ p₁ u)) (vc p₀ p₁ u) = quadForm2 (q p₀) (vc p₀ p₁ 0)) ∧
        (∀ u ∈ Icc (-1 / 4 : ℝ) (5 / 4),
          euclidNorm2 (vc p₀ p₁ u - (p₁ - p₀)) ≤ C_bvp * euclidSqFin 2 (p₁ - p₀)) ∧
        euclidNorm2 (c p₀ p₁ (1 / 2) - (1 / 2 : ℝ) • (p₀ + p₁)) ≤
          C_bvp * euclidSqFin 2 (p₁ - p₀) ∧
        (∫ u in (0 : ℝ)..1, Real.sqrt (euclidSqFin 2 (vc p₀ p₁ u))) ≤
          C_bvp * euclidNorm2 (p₁ - p₀) := by
  let U₃ : Set Vec3 := {z : Vec3 | projVec2 z ∈ U₂}
  have hU₃ : IsOpen U₃ := hU₂.preimage continuous_projVec2
  have h0_U₃ : (0 : Vec3) ∈ U₃ := by
    show projVec2 0 ∈ U₂
    have : projVec2 0 = 0 := by ext a; fin_cases a <;> rfl
    rw [this]; exact h0_U₂
  let h_B := blockMetric2To3 q
  have hpr_cd : ContDiff ℝ (⊤ : ℕ∞) projVec2 := by
    have : projVec2 = ⇑(ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.castSucc) := by
      ext z a; fin_cases a <;> rfl
    rw [this]; exact (ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.castSucc).contDiff
  have hhB_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h_B z i j) U₃ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [h_B, blockMetric2To3]
    · exact (hq_cd 0 0).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact (hq_cd 0 1).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact contDiffOn_const
    · exact (hq_cd 1 0).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact (hq_cd 1 1).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hhB_symm : ∀ z ∈ U₃, (h_B z).IsSymm := by
    intro z hz
    ext i j
    have hqs := hq_symm (projVec2 z) hz
    have h01 : q (projVec2 z) 1 0 = q (projVec2 z) 0 1 := by
      have := congr_fun (congr_fun hqs 0) 1
      simpa [Matrix.transpose_apply] using this
    fin_cases i <;> fin_cases j <;> simp [h_B, blockMetric2To3, h01]
  have hhB_det : ∀ z ∈ U₃, IsUnit (h_B z).det := by
    intro z hz
    dsimp [h_B, blockMetric2To3]
    rw [(blockMetric2To3_det_and_inv (hq_det (projVec2 z) hz)).1]
    exact hq_det (projVec2 z) hz
  obtain ⟨r_bvp, C_bvp, γ, V, A_raw, hr_pos, hC_ge1, hcl_sub, hV0_cont, hBVP⟩ :=
    exists_short_metric3_geodesic_bvp hU₃ h0_U₃ hhB_cd hhB_symm hhB_det
  have hcl2_sub : euclidClosedBall2 0 (9 * r_bvp) ⊆ U₂ := by
    intro p hp
    have hz_mem : splitVec3 p 0 ∈ euclidClosedBall3 0 (9 * r_bvp) := by
      refine ⟨by linarith [hr_pos], ?_⟩
      rw [sub_zero, euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero]
      have hp' : euclidSqFin 2 (p - 0) ≤ (9 * r_bvp) ^ 2 := hp
      rwa [sub_zero] at hp'
    have h1 : projVec2 (splitVec3 p 0) ∈ U₂ := hcl_sub hz_mem
    rwa [projVec2_splitVec3] at h1
  let lift0 : Vec2 → Vec3 := fun p => splitVec3 p 0
  have hlift0_cont : Continuous lift0 :=
    continuous_splitVec3.comp (continuous_id.prodMk continuous_const)
  have hlift0_ball : ∀ {r : ℝ}, 0 < r → ∀ p ∈ euclidBall2 0 r, lift0 p ∈ euclidBall3 0 r := by
    intro r hr p hp
    refine ⟨hr, ?_⟩
    dsimp [lift0]
    rw [sub_zero, euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero]
    have hp' : euclidSqFin 2 (p - 0) < r ^ 2 := hp.2
    rwa [sub_zero] at hp'
  let c : Vec2 → Vec2 → ℝ → Vec2 := fun p₀ p₁ u => projVec2 (γ (lift0 p₀) (lift0 p₁) u)
  let vc : Vec2 → Vec2 → ℝ → Vec2 := fun p₀ p₁ u => projVec2 (V (lift0 p₀) (lift0 p₁) u)
  let ac : Vec2 → Vec2 → ℝ → Vec2 := fun p₀ p₁ u => projVec2 (A_raw (lift0 p₀) (lift0 p₁) u)
  have hvc0_cont : ContinuousOn (fun p : Vec2 × Vec2 => vc p.1 p.2 0)
      (euclidBall2 0 r_bvp ×ˢ euclidBall2 0 r_bvp) :=
    continuous_projVec2.comp_continuousOn
      (hV0_cont.comp (hlift0_cont.prodMap hlift0_cont).continuousOn
        fun p hp => ⟨hlift0_ball hr_pos p.1 hp.1, hlift0_ball hr_pos p.2 hp.2⟩)
  refine ⟨r_bvp, C_bvp, c, vc, ac, hr_pos, hC_ge1, hcl2_sub, hvc0_cont, ?_⟩
  intro p₀ hp₀ p₁ hp₁
  obtain ⟨hγ_cd, hγ_in9, hγ0, hγ1, hγ_hd, hV_hd, hgeod, hnorm_eq, hV_err, hmid_err, hlen_le⟩ :=
    hBVP (lift0 p₀) (hlift0_ball hr_pos p₀ hp₀) (lift0 p₁) (hlift0_ball hr_pos p₁ hp₁)
  -- Show the `z`-coordinate `γ ... u 2` and `V ... u 2` vanish identically on `(-1/4, 5/4)`
  have hγ_U₃ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), projVec2 (γ (lift0 p₀) (lift0 p₁) u) ∈ U₂ := by
    intro u hu
    have h9 : γ (lift0 p₀) (lift0 p₁) u ∈ euclidClosedBall3 0 (9 * r_bvp) :=
      ⟨by linarith [hr_pos], le_of_lt (hγ_in9 u hu).2⟩
    exact hcl_sub h9
  have hA2_zero : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), A_raw (lift0 p₀) (lift0 p₁) u 2 = 0 := by
    intro u hu
    have hg2 := hgeod u hu 2
    dsimp [h_B] at hg2
    have hΓ2 := (christoffel3_blockMetric2To3 hU₂ hq_cd hq_det (hγ_U₃ u hu)).1
    simp only [hΓ2, zero_mul, Finset.sum_const_zero, add_zero] at hg2
    exact hg2
  have hV2_const : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      V (lift0 p₀) (lift0 p₁) u 2 = V (lift0 p₀) (lift0 p₁) 0 2 := by
    intro u hu
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
    refine (convex_Ioo (-1 / 4 : ℝ) (5 / 4)).is_const_of_fderivWithin_eq_zero
      (fun r hr => (hV_hd r hr 2).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
      hu h0_mem
    rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hr) (hV_hd r hr 2).differentiableAt]
    ext1
    simpa [hA2_zero r hr] using (hV_hd r hr 2).deriv
  have hV2_zero : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), V (lift0 p₀) (lift0 p₁) u 2 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
    have h1_mem : (1 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
    let v20 := V (lift0 p₀) (lift0 p₁) 0 2
    have hlin : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        γ (lift0 p₀) (lift0 p₁) u 2 - u * v20 =
          γ (lift0 p₀) (lift0 p₁) 0 2 - 0 * v20 := by
      intro u hu
      have hd_all : ∀ r ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
          HasDerivAt (fun t => γ (lift0 p₀) (lift0 p₁) t 2 - t * v20) 0 r := by
        intro r hr
        have h1 := hγ_hd r hr 2
        rw [hV2_const r hr] at h1
        have h2 : HasDerivAt (fun t : ℝ => t * v20) v20 r := by
          simpa using (hasDerivAt_id r).mul_const v20
        simpa [v20] using h1.fun_sub h2
      refine (convex_Ioo (-1 / 4 : ℝ) (5 / 4)).is_const_of_fderivWithin_eq_zero
        (fun r hr => (hd_all r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => ?_) hu h0_mem
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hr) (hd_all r hr).differentiableAt]
      ext1
      simpa using (hd_all r hr).deriv
    have h_at1 := hlin 1 h1_mem
    rw [hγ0, hγ1] at h_at1
    simp only [lift0, splitVec3_coord2, one_mul, zero_mul, sub_self, zero_sub, neg_eq_zero] at h_at1
    intro u hu
    rw [hV2_const u hu]
    exact h_at1
  have hnorm2_le3 : ∀ z : Vec3, euclidNorm2 (projVec2 z) ≤ euclidNorm3 z := by
    intro z
    unfold euclidNorm2 euclidNorm3 euclidNormSq3
    apply Real.sqrt_le_sqrt
    have hsq_eq : euclidSqFin 3 z = ∑ i : Fin 3, (z i) ^ 2 := rfl
    have := euclidSq3_splitVec3 (projVec2 z) (z 2)
    rw [splitVec3_projVec2, hsq_eq] at this
    linarith only [this, sq_nonneg (z 2)]
  have hsq2_eq : euclidSqFin 3 (lift0 p₁ - lift0 p₀) = euclidSqFin 2 (p₁ - p₀) := by
    have hsub : lift0 p₁ - lift0 p₀ = splitVec3 (p₁ - p₀) 0 := by
      ext i; fin_cases i <;> simp [lift0, splitVec3]
    rw [hsub, euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero]
  have hnorm3_lift_eq : euclidNorm3 (lift0 p₁ - lift0 p₀) = euclidNorm2 (p₁ - p₀) := by
    unfold euclidNorm3 euclidNormSq3 euclidNorm2
    change Real.sqrt (euclidSqFin 3 (lift0 p₁ - lift0 p₀)) = _
    rw [hsq2_eq]
  refine ⟨hpr_cd.comp_contDiffOn hγ_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h9 := (hγ_in9 u hu).2
    refine ⟨by linarith [hr_pos], ?_⟩
    change euclidSqFin 2 (projVec2 (γ (lift0 p₀) (lift0 p₁) u) - 0) < (9 * r_bvp) ^ 2
    rw [sub_zero]
    have hle : euclidSqFin 2 (projVec2 (γ (lift0 p₀) (lift0 p₁) u)) ≤
        euclidSqFin 3 (γ (lift0 p₀) (lift0 p₁) u - 0) := by
      rw [sub_zero]
      have := euclidSq3_splitVec3 (projVec2 (γ (lift0 p₀) (lift0 p₁) u))
        (γ (lift0 p₀) (lift0 p₁) u 2)
      rw [splitVec3_projVec2] at this
      linarith only [this, sq_nonneg (γ (lift0 p₀) (lift0 p₁) u 2)]
    exact lt_of_le_of_lt hle h9
  · dsimp [c]; rw [hγ0]; exact projVec2_splitVec3 p₀ 0
  · dsimp [c]; rw [hγ1]; exact projVec2_splitVec3 p₁ 0
  · intro u hu a; fin_cases a <;> exact hγ_hd u hu _
  · intro u hu a; fin_cases a <;> exact hV_hd u hu _
  · intro u hu d
    have hg := hgeod u hu d.castSucc
    dsimp [h_B] at hg
    have hΓ := (christoffel3_blockMetric2To3 hU₂ hq_cd hq_det (hγ_U₃ u hu)).2 d
    have hv2 := hV2_zero u hu
    dsimp [ac, vc, c]
    simp only [Fin.sum_univ_three] at hg
    simp only [Fin.sum_univ_two]
    rw [hv2] at hg
    simp only [mul_zero, zero_mul, add_zero] at hg
    rw [← hΓ 0 0, ← hΓ 0 1, ← hΓ 1 0, ← hΓ 1 1]
    fin_cases d <;>
      · simp only [projVec2, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hg
  · intro u hu
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
    have hquad_eq : ∀ r ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        quadForm3 (h_B (γ (lift0 p₀) (lift0 p₁) r)) (V (lift0 p₀) (lift0 p₁) r) =
          quadForm2 (q (c p₀ p₁ r)) (vc p₀ p₁ r) := by
      intro r hr
      have hv2 := hV2_zero r hr
      unfold quadForm3 bilinForm3 quadForm2 bilinForm2
      dsimp [h_B, blockMetric2To3, c, vc, projVec2]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, hv2]
      ring
    have heq := hnorm_eq u hu
    have hc0 : c p₀ p₁ 0 = p₀ := by dsimp [c]; rw [hγ0]; exact projVec2_splitVec3 p₀ 0
    have h0_eq := hquad_eq 0 h0_mem
    rw [hc0] at h0_eq
    have hγ0_eq : h_B (γ (lift0 p₀) (lift0 p₁) 0) = h_B (lift0 p₀) := by rw [hγ0]
    rw [hγ0_eq] at h0_eq
    rw [← hquad_eq u hu, heq, h0_eq]
  · intro u hu
    have herr := hV_err u hu
    rw [hsq2_eq] at herr
    have hpr : vc p₀ p₁ u - (p₁ - p₀) =
        projVec2 (V (lift0 p₀) (lift0 p₁) u - (lift0 p₁ - lift0 p₀)) := by
      ext a; fin_cases a <;> simp [vc, projVec2, lift0, splitVec3]
    rw [hpr]
    exact (hnorm2_le3 _).trans herr
  · rw [← hsq2_eq]
    have hpr : c p₀ p₁ (1 / 2) - (1 / 2 : ℝ) • (p₀ + p₁) =
        projVec2 (γ (lift0 p₀) (lift0 p₁) (1 / 2) -
          (1 / 2 : ℝ) • (lift0 p₀ + lift0 p₁)) := by
      ext a; fin_cases a <;> simp [c, projVec2, lift0, splitVec3] <;> ring
    rw [hpr]
    exact (hnorm2_le3 _).trans hmid_err
  · rw [← hnorm3_lift_eq]
    refine le_trans ?_ hlen_le
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hvc_cont : ∀ a : Fin 2, ContinuousOn (fun r => vc p₀ p₁ r a) (Icc 0 1) :=
        fun a u hu => by
          fin_cases a <;>
            exact (hV_hd u ⟨by linarith [hu.1], by linarith [hu.2]⟩ _).continuousAt.continuousWithinAt
      exact Real.continuous_sqrt.comp_continuousOn
        (continuousOn_finsetSum univ fun a _ => (continuous_pow 2).comp_continuousOn (hvc_cont a))
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hV_cont : ∀ i : Fin 3, ContinuousOn (fun r => V (lift0 p₀) (lift0 p₁) r i) (Icc 0 1) :=
        fun i u hu =>
          (hV_hd u ⟨by linarith [hu.1], by linarith [hu.2]⟩ i).continuousAt.continuousWithinAt
      exact Real.continuous_sqrt.comp_continuousOn
        (continuousOn_finsetSum univ fun i _ => (continuous_pow 2).comp_continuousOn (hV_cont i))
    · intro u hu
      apply Real.sqrt_le_sqrt
      have := euclidSq3_splitVec3 (vc p₀ p₁ u) (V (lift0 p₀) (lift0 p₁) u 2)
      rw [splitVec3_projVec2] at this
      linarith only [this, sq_nonneg (V (lift0 p₀) (lift0 p₁) u 2)]

/-- `3D` optical warped metric `h_fl(ϕ, y, s) = ρ(y, s)² (-(dϕ + β_y dy + β_s ds)² + q(y, s))`
in flow coordinates `z = (ϕ, y, s)` (`projYS3 z = ![z 1, z 2]`), corresponding to Radu `(4.49)`. -/
def projYS3 (z : Vec3) : Vec2 :=
  ![z 1, z 2]

def opticalWarpedMetric3 (ρ_sq : Vec2 → ℝ) (β : Fin 2 → Vec2 → ℝ) (q : Sym2Field2) : Sym2Field3 :=
  fun z =>
    let p := projYS3 z
    let r2 := ρ_sq p
    Matrix.of
      ![![-r2, -r2 * β 0 p, -r2 * β 1 p],
        ![-r2 * β 0 p, r2 * (q p 0 0 - β 0 p * β 0 p), r2 * (q p 0 1 - β 0 p * β 1 p)],
        ![-r2 * β 1 p, r2 * (q p 1 0 - β 1 p * β 0 p), r2 * (q p 1 1 - β 1 p * β 1 p)]]

lemma opticalWarpedMetric3_quadForm (ρ_sq : Vec2 → ℝ) (β : Fin 2 → Vec2 → ℝ) (q : Sym2Field2)
    (z u : Vec3) :
    let p := projYS3 z
    quadForm3 (opticalWarpedMetric3 ρ_sq β q z) u =
      ρ_sq p * (-(u 0 + β 0 p * u 1 + β 1 p * u 2) ^ 2 + quadForm2 (q p) ![u 1, u 2]) := by
  intro p
  unfold quadForm3 bilinForm3 quadForm2 bilinForm2 opticalWarpedMetric3
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  dsimp [p]
  ring

lemma opticalWarpedMetric3_inv {r2 b0 b1 : ℝ} (hr2 : r2 ≠ 0)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ_symm : Q.IsSymm) (hQ_det : IsUnit Q.det) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![-r2, -r2 * b0, -r2 * b1],
          ![-r2 * b0, r2 * (Q 0 0 - b0 * b0), r2 * (Q 0 1 - b0 * b1)],
          ![-r2 * b1, r2 * (Q 1 0 - b1 * b0), r2 * (Q 1 1 - b1 * b1)]]
    let g0 : ℝ := Q⁻¹ 0 0 * b0 + Q⁻¹ 0 1 * b1
    let g1 : ℝ := Q⁻¹ 1 0 * b0 + Q⁻¹ 1 1 * b1
    let gsq : ℝ := b0 * g0 + b1 * g1
    IsUnit M.det ∧
    M⁻¹ = r2⁻¹ • Matrix.of
      ![![-1 + gsq, -g0, -g1],
        ![-g0, Q⁻¹ 0 0, Q⁻¹ 0 1],
        ![-g1, Q⁻¹ 1 0, Q⁻¹ 1 1]] := by
  intro M g0 g1 gsq
  let M_inv : Matrix (Fin 3) (Fin 3) ℝ :=
    r2⁻¹ • Matrix.of
      ![![-1 + gsq, -g0, -g1],
        ![-g0, Q⁻¹ 0 0, Q⁻¹ 0 1],
        ![-g1, Q⁻¹ 1 0, Q⁻¹ 1 1]]
  have hQinv_symm : Q⁻¹ 1 0 = Q⁻¹ 0 1 := by
    have ht : (Q⁻¹).transpose = Q⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hQ_symm.eq]
    have := congr_fun (congr_fun ht 0) 1
    simpa [Matrix.transpose_apply] using this
  have hQ_mul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have h00 : Q 0 0 * Q⁻¹ 0 0 + Q 0 1 * Q⁻¹ 1 0 = 1 := by
    have := congr_fun (congr_fun hQ_mul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : Q 0 0 * Q⁻¹ 0 1 + Q 0 1 * Q⁻¹ 1 1 = 0 := by
    have := congr_fun (congr_fun hQ_mul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : Q 1 0 * Q⁻¹ 0 0 + Q 1 1 * Q⁻¹ 1 0 = 0 := by
    have := congr_fun (congr_fun hQ_mul 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : Q 1 0 * Q⁻¹ 0 1 + Q 1 1 * Q⁻¹ 1 1 = 1 := by
    have := congr_fun (congr_fun hQ_mul 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hr_mul : r2 * r2⁻¹ = 1 := mul_inv_cancel₀ hr2
  have hMM : M * M_inv = 1 := by
    rw [hQinv_symm] at h00 h10
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, M_inv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      dsimp [gsq, g0, g1] <;>
      ((try simp_rw [hQinv_symm]); field_simp [hr2])
    · ring
    · ring
    · ring
    · linear_combination -b0 * h00 - b1 * h01
    · linear_combination h00
    · linear_combination h01
    · linear_combination -b0 * h10 - b1 * h11
    · linear_combination h10
    · linear_combination h11
  have hdet_unit : IsUnit M.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have h1 := congr_arg Matrix.det hMM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact ⟨hdet_unit, Matrix.inv_eq_right_inv hMM⟩

/-- Conformal rescaling formula for `3D` Christoffel symbols: if `h₂ z = φ z • h₁ z` with
`φ z ≠ 0` and `IsUnit (h₁ z).det`, then
`Γ(h₂)^k_{i j} = Γ(h₁)^k_{i j} + (2 φ)⁻¹ (∂_i φ δ^k_j + ∂_j φ δ^k_i - h_{1, i j} ∑_l (h₁⁻¹)_{k l} ∂_l φ)`. -/
lemma christoffel3_conformal_smul
    {φ : Vec3 → ℝ} {h₁ : Sym2Field3} {z : Vec3}
    (hφ_ne : φ z ≠ 0) (hφ_d : DifferentiableAt ℝ φ z)
    (hh₁_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w => h₁ w i j) z)
    (hh₁_symm : (h₁ z).IsSymm) (hh₁_det : IsUnit (h₁ z).det)
    (k i j : Fin 3) :
    christoffel3 (fun w => φ w • h₁ w) z k i j =
      christoffel3 h₁ z k i j +
        (1 / (2 * φ z)) *
          ((if k = j then pderiv3 i φ z else 0) +
           (if k = i then pderiv3 j φ z else 0) -
           h₁ z i j * ∑ l : Fin 3, (h₁ z)⁻¹ k l * pderiv3 l φ z) := by
  have hinv_smul : (φ z • h₁ z)⁻¹ = (φ z)⁻¹ • (h₁ z)⁻¹ := by
    have hmul : (φ z • h₁ z) * ((φ z)⁻¹ • (h₁ z)⁻¹) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hφ_ne, one_smul]
      exact Matrix.mul_nonsing_inv (h₁ z) hh₁_det
    exact Matrix.inv_eq_right_inv hmul
  have hp_smul : ∀ a b c : Fin 3,
      pderiv3 a (fun w => (φ w • h₁ w) b c) z =
        pderiv3 a φ z * h₁ z b c + φ z * pderiv3 a (fun w => h₁ w b c) z :=
    fun a b c => pderiv3_mul hφ_d (hh₁_d b c) a
  have hmul_id : (h₁ z)⁻¹ * h₁ z = 1 := Matrix.nonsing_inv_mul (h₁ z) hh₁_det
  have hkr : ∀ a : Fin 3,
      ∑ l : Fin 3, (h₁ z)⁻¹ k l * h₁ z a l = if k = a then 1 else 0 := by
    intro a
    have hsym_al : ∀ l : Fin 3, h₁ z a l = h₁ z l a := fun l => by
      have := congr_fun (congr_fun hh₁_symm l) a
      simpa [Matrix.transpose_apply] using this
    simp_rw [hsym_al]
    have := congr_fun (congr_fun hmul_id k) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hφ_cancel : (φ z)⁻¹ * φ z = 1 := inv_mul_cancel₀ hφ_ne
  unfold christoffel3
  rw [hinv_smul]
  have hsplit :
      (1 / 2 : ℝ) * ∑ l : Fin 3, (((φ z)⁻¹ • (h₁ z)⁻¹) k l) *
        (pderiv3 i (fun w => (φ w • h₁ w) j l) z +
         pderiv3 j (fun w => (φ w • h₁ w) i l) z -
         pderiv3 l (fun w => (φ w • h₁ w) i j) z) =
      (1 / 2 : ℝ) * (((φ z)⁻¹ * φ z) * ∑ l : Fin 3, (h₁ z)⁻¹ k l *
        (pderiv3 i (fun w => h₁ w j l) z +
         pderiv3 j (fun w => h₁ w i l) z -
         pderiv3 l (fun w => h₁ w i j) z)) +
      (1 / (2 * φ z)) *
        (pderiv3 i φ z * (∑ l : Fin 3, (h₁ z)⁻¹ k l * h₁ z j l) +
         pderiv3 j φ z * (∑ l : Fin 3, (h₁ z)⁻¹ k l * h₁ z i l) -
         h₁ z i j * ∑ l : Fin 3, (h₁ z)⁻¹ k l * pderiv3 l φ z) := by
    simp_rw [hp_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hsplit, hφ_cancel, one_mul, hkr j, hkr i]
  congr 2
  split_ifs <;> ring

lemma pderiv3_comp_projYS3 {f : Vec2 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f (projYS3 z)) :
    pderiv3 0 (fun w => f (projYS3 w)) z = 0 ∧
    pderiv3 1 (fun w => f (projYS3 w)) z = pderiv2 0 f (projYS3 z) ∧
    pderiv3 2 (fun w => f (projYS3 w)) z = pderiv2 1 f (projYS3 z) := by
  let L_ys : Vec3 →L[ℝ] Vec2 :=
    ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.succ
  have hys_pt : ∀ w : Vec3, projYS3 w = L_ys w := by
    intro w; ext a; fin_cases a <;> rfl
  have hys_eq : (fun w => f (projYS3 w)) = f ∘ L_ys := by
    ext w; dsimp; rw [hys_pt w]
  have hf' : DifferentiableAt ℝ f (L_ys z) := by rwa [← hys_pt z]
  have hfd : fderiv ℝ (fun w => f (projYS3 w)) z = (fderiv ℝ f (projYS3 z)).comp L_ys := by
    rw [hys_eq, fderiv_comp z hf' L_ys.differentiableAt, ← hys_pt z, L_ys.fderiv]
  have hL0 : L_ys (basisVec3 0) = 0 := by ext a; fin_cases a <;> rfl
  have hL1 : L_ys (basisVec3 1) = basisVec2 0 := by ext a; fin_cases a <;> rfl
  have hL2 : L_ys (basisVec3 2) = basisVec2 1 := by ext a; fin_cases a <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold pderiv3; rw [hfd, ContinuousLinearMap.comp_apply, hL0, map_zero]
  · unfold pderiv3 pderiv2; rw [hfd, ContinuousLinearMap.comp_apply, hL1]
  · unfold pderiv3 pderiv2; rw [hfd, ContinuousLinearMap.comp_apply, hL2]

/-- Unit-warped (`ρ ≡ 1`) optical metric `-(dϕ + β_y dy + β_s ds)² + q(y, s)`. -/
def opticalUnitMetric3 (β : Fin 2 → Vec2 → ℝ) (q : Sym2Field2) : Sym2Field3 :=
  opticalWarpedMetric3 (fun _ => 1) β q

lemma opticalWarpedMetric3_eq_smul (ρ_sq : Vec2 → ℝ) (β : Fin 2 → Vec2 → ℝ) (q : Sym2Field2)
    (z : Vec3) :
    opticalWarpedMetric3 ρ_sq β q z = ρ_sq (projYS3 z) • opticalUnitMetric3 β q z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opticalWarpedMetric3, opticalUnitMetric3]

/-- Exact Christoffel quadratic contraction of `opticalUnitMetric3 β q` when `dβ = 0`
(`∂_y β_s = ∂_s β_y`) at `p = projYS3 z`: for `u₂ = ![u 1, u 2]`, the `(y, s)`-components reduce
to the `2D` `q`-Christoffel contraction `Γ(q)^A_{B C} u₂^B u₂^C`, and the `ϕ`-component reduces to
`(∂_B β_C) u₂^B u₂^C - ∑_A β_A (Γ(q)^A_{B C} u₂^B u₂^C)`. -/
lemma christoffel3_opticalUnitMetric3_quad
    {β : Fin 2 → Vec2 → ℝ} {q : Sym2Field2} {z : Vec3}
    (hβ_d : ∀ a : Fin 2, DifferentiableAt ℝ (β a) (projYS3 z))
    (hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q p a b) (projYS3 z))
    (hq_symm_nhds : ∀ᶠ w in 𝓝 (projYS3 z), (q w).IsSymm)
    (hq_det : IsUnit (q (projYS3 z)).det)
    (hdβ : pderiv2 0 (β 1) (projYS3 z) = pderiv2 1 (β 0) (projYS3 z))
    (u : Vec3) :
    let p := projYS3 z
    let u₂ : Vec2 := ![u 1, u 2]
    let Γ₂ : Fin 2 → ℝ := fun c =>
      ∑ a : Fin 2, ∑ b : Fin 2, christoffel2 q p c a b * u₂ a * u₂ b
    (∑ i : Fin 3, ∑ j : Fin 3,
      christoffel3 (opticalUnitMetric3 β q) z 1 i j * u i * u j = Γ₂ 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
      christoffel3 (opticalUnitMetric3 β q) z 2 i j * u i * u j = Γ₂ 1) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
      christoffel3 (opticalUnitMetric3 β q) z 0 i j * u i * u j =
        (∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β b) p * u₂ a * u₂ b) -
        (β 0 p * Γ₂ 0 + β 1 p * Γ₂ 1)) := by
  intro p u₂ Γ₂
  have hq_symm : (q p).IsSymm := hq_symm_nhds.self_of_nhds
  obtain ⟨hU_det, _⟩ :=
    @opticalWarpedMetric3_inv 1 (β 0 p) (β 1 p) one_ne_zero (q p) hq_symm hq_det
  have hU_unit : IsUnit (opticalUnitMetric3 β q z).det := by
    change IsUnit (opticalWarpedMetric3 (fun _ => 1) β q z).det
    dsimp [opticalWarpedMetric3] at hU_det ⊢
    simpa only [one_mul] using hU_det
  have hq01 : q p 1 0 = q p 0 1 := by
    have := congr_fun (congr_fun hq_symm 0) 1
    simpa [Matrix.transpose_apply] using this
  have hp2_qsym : ∀ a : Fin 2,
      pderiv2 a (fun w => q w 1 0) p = pderiv2 a (fun w => q w 0 1) p := by
    intro a
    have hev : (fun w => q w 1 0) =ᶠ[𝓝 p] fun w => q w 0 1 := by
      filter_upwards [hq_symm_nhds] with w hw
      have := congr_fun (congr_fun hw 0) 1
      simpa [Matrix.transpose_apply] using this
    unfold pderiv2
    rw [hev.fderiv_eq]
  -- Multiply both candidate vectors on the left by `hU z = opticalUnitMetric3 β q z`
  let hU := opticalUnitMetric3 β q
  let lhs : Vec3 := fun k => ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 hU z k i j * u i * u j
  let rhs : Vec3 :=
    ![(∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β b) p * u₂ a * u₂ b) -
        (β 0 p * Γ₂ 0 + β 1 p * Γ₂ 1),
      Γ₂ 0,
      Γ₂ 1]
  have hhU_symm : (hU z).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hU, opticalUnitMetric3, opticalWarpedMetric3, p, hq01, mul_comm]
  have hhU_mul_lhs : ∀ m : Fin 3,
      ((hU z).mulVec lhs) m =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (fun w => hU w j m) z +
           pderiv3 j (fun w => hU w i m) z -
           pderiv3 m (fun w => hU w i j) z) * u i * u j := by
    intro m
    have hmul : hU z * (hU z)⁻¹ = 1 := Matrix.mul_nonsing_inv (hU z) hU_unit
    have hkr : ∀ l : Fin 3,
        ∑ k : Fin 3, hU z m k * (hU z)⁻¹ k l = if m = l then 1 else 0 := by
      intro l
      have := congr_fun (congr_fun hmul m) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    dsimp [lhs]
    unfold christoffel3
    have hrew :
        ((hU z).mulVec (fun k =>
          ∑ i : Fin 3, ∑ j : Fin 3,
            ((1 / 2 : ℝ) * ∑ l : Fin 3, (hU z)⁻¹ k l *
              (pderiv3 i (fun w => hU w j l) z +
               pderiv3 j (fun w => hU w i l) z -
               pderiv3 l (fun w => hU w i j) z)) * u i * u j)) m =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ l : Fin 3, (∑ k : Fin 3, hU z m k * (hU z)⁻¹ k l) *
            (pderiv3 i (fun w => hU w j l) z +
             pderiv3 j (fun w => hU w i l) z -
             pderiv3 l (fun w => hU w i j) z)) * u i * u j := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hrew]
    simp_rw [hkr]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hq_mul_Γ₂ : ∀ d : Fin 2,
      ∑ c : Fin 2, q p d c * Γ₂ c =
        (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
          (pderiv2 a (fun w => q w b d) p +
           pderiv2 b (fun w => q w a d) p -
           pderiv2 d (fun w => q w a b) p) * u₂ a * u₂ b := by
    intro d
    have hmul2 : q p * (q p)⁻¹ = 1 := Matrix.mul_nonsing_inv (q p) hq_det
    have hkr2 : ∀ e : Fin 2,
        ∑ c : Fin 2, q p d c * (q p)⁻¹ c e = if d = e then 1 else 0 := by
      intro e
      have := congr_fun (congr_fun hmul2 d) e
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    dsimp [Γ₂]
    unfold christoffel2
    have hrew :
        (∑ c : Fin 2, q p d c *
          ∑ a : Fin 2, ∑ b : Fin 2,
            ((1 / 2 : ℝ) * ∑ e : Fin 2, (q p)⁻¹ c e *
              (pderiv2 a (fun w => q w b e) p +
               pderiv2 b (fun w => q w a e) p -
               pderiv2 e (fun w => q w a b) p)) * u₂ a * u₂ b) =
        (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
          (∑ e : Fin 2, (∑ c : Fin 2, q p d c * (q p)⁻¹ c e) *
            (pderiv2 a (fun w => q w b e) p +
             pderiv2 b (fun w => q w a e) p -
             pderiv2 e (fun w => q w a b) p)) * u₂ a * u₂ b := by
      simp only [Fin.sum_univ_two]; ring
    rw [hrew]
    simp_rw [hkr2]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Evaluate `pderiv3` of each entry of `hU`
  have hp2_neg : ∀ (a : Fin 2) (g : Vec2 → ℝ), pderiv2 a (fun w => -g w) p = -pderiv2 a g p := by
    intro a g
    change pderiv2 a (-g) p = -pderiv2 a g p
    unfold pderiv2; rw [fderiv_neg]; simp
  have hp2_sub_mul : ∀ (a c d e f : Fin 2),
      DifferentiableAt ℝ (fun w => q w c d) p →
      pderiv2 a (fun w => q w c d - β e w * β f w) p =
        pderiv2 a (fun w => q w c d) p -
        (pderiv2 a (β e) p * β f p + β e p * pderiv2 a (β f) p) := by
    intro a c d e f hqd
    have hd : HasFDerivAt (fun w => q w c d - β e w * β f w)
        (fderiv ℝ (fun w => q w c d) p -
          ((β e p) • fderiv ℝ (β f) p + (β f p) • fderiv ℝ (β e) p)) p :=
      hqd.hasFDerivAt.sub ((hβ_d e).hasFDerivAt.mul (hβ_d f).hasFDerivAt)
    unfold pderiv2
    rw [hd.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hp_entry : ∀ (k : Fin 3) (i j : Fin 3),
      pderiv3 k (fun w => hU w i j) z =
        match k with
        | 0 => 0
        | 1 =>
          match i, j with
          | 0, 0 => 0
          | 0, 1 => -pderiv2 0 (β 0) p
          | 0, 2 => -pderiv2 0 (β 1) p
          | 1, 0 => -pderiv2 0 (β 0) p
          | 1, 1 => pderiv2 0 (fun w => q w 0 0) p - 2 * β 0 p * pderiv2 0 (β 0) p
          | 1, 2 => pderiv2 0 (fun w => q w 0 1) p -
              (pderiv2 0 (β 0) p * β 1 p + β 0 p * pderiv2 0 (β 1) p)
          | 2, 0 => -pderiv2 0 (β 1) p
          | 2, 1 => pderiv2 0 (fun w => q w 0 1) p -
              (pderiv2 0 (β 1) p * β 0 p + β 1 p * pderiv2 0 (β 0) p)
          | 2, 2 => pderiv2 0 (fun w => q w 1 1) p - 2 * β 1 p * pderiv2 0 (β 1) p
        | 2 =>
          match i, j with
          | 0, 0 => 0
          | 0, 1 => -pderiv2 1 (β 0) p
          | 0, 2 => -pderiv2 1 (β 1) p
          | 1, 0 => -pderiv2 1 (β 0) p
          | 1, 1 => pderiv2 1 (fun w => q w 0 0) p - 2 * β 0 p * pderiv2 1 (β 0) p
          | 1, 2 => pderiv2 1 (fun w => q w 0 1) p -
              (pderiv2 1 (β 0) p * β 1 p + β 0 p * pderiv2 1 (β 1) p)
          | 2, 0 => -pderiv2 1 (β 1) p
          | 2, 1 => pderiv2 1 (fun w => q w 0 1) p -
              (pderiv2 1 (β 1) p * β 0 p + β 1 p * pderiv2 1 (β 0) p)
          | 2, 2 => pderiv2 1 (fun w => q w 1 1) p - 2 * β 1 p * pderiv2 1 (β 1) p := by
    intro k i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hf : (fun w => hU w 0 0) = fun _ => (-1 : ℝ) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf, pderiv3_const]; fin_cases k <;> rfl
    · have hf : (fun w => hU w 0 1) = fun w => (-β 0 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => -β 0 w) ((hβ_d 0).neg) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_neg]
      · rw [hc.2.2, hp2_neg]
    · have hf : (fun w => hU w 0 2) = fun w => (-β 1 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => -β 1 w) ((hβ_d 1).neg) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_neg]
      · rw [hc.2.2, hp2_neg]
    · have hf : (fun w => hU w 1 0) = fun w => (-β 0 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => -β 0 w) ((hβ_d 0).neg) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_neg]
      · rw [hc.2.2, hp2_neg]
    · have hf : (fun w => hU w 1 1) = fun w => (q (projYS3 w) 0 0 - β 0 (projYS3 w) * β 0 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => q w 0 0 - β 0 w * β 0 w)
        ((hq_d 0 0).sub ((hβ_d 0).fun_mul (hβ_d 0))) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_sub_mul 0 0 0 0 0 (hq_d 0 0)]; ring
      · rw [hc.2.2, hp2_sub_mul 1 0 0 0 0 (hq_d 0 0)]; ring
    · have hf : (fun w => hU w 1 2) = fun w => (q (projYS3 w) 0 1 - β 0 (projYS3 w) * β 1 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => q w 0 1 - β 0 w * β 1 w)
        ((hq_d 0 1).sub ((hβ_d 0).fun_mul (hβ_d 1))) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_sub_mul 0 0 1 0 1 (hq_d 0 1)]
      · rw [hc.2.2, hp2_sub_mul 1 0 1 0 1 (hq_d 0 1)]
    · have hf : (fun w => hU w 2 0) = fun w => (-β 1 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => -β 1 w) ((hβ_d 1).neg) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_neg]
      · rw [hc.2.2, hp2_neg]
    · have hf : (fun w => hU w 2 1) = fun w => (q (projYS3 w) 1 0 - β 1 (projYS3 w) * β 0 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => q w 1 0 - β 1 w * β 0 w)
        ((hq_d 1 0).sub ((hβ_d 1).fun_mul (hβ_d 0))) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_sub_mul 0 1 0 1 0 (hq_d 1 0), hp2_qsym 0]
      · rw [hc.2.2, hp2_sub_mul 1 1 0 1 0 (hq_d 1 0), hp2_qsym 1]
    · have hf : (fun w => hU w 2 2) = fun w => (q (projYS3 w) 1 1 - β 1 (projYS3 w) * β 1 (projYS3 w)) := by
        ext w; simp [hU, opticalUnitMetric3, opticalWarpedMetric3]
      rw [hf]
      have hc := pderiv3_comp_projYS3 (f := fun w => q w 1 1 - β 1 w * β 1 w)
        ((hq_d 1 1).sub ((hβ_d 1).fun_mul (hβ_d 1))) (z := z)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hc.1
      · rw [hc.2.1, hp2_sub_mul 0 1 1 1 1 (hq_d 1 1)]; ring
      · rw [hc.2.2, hp2_sub_mul 1 1 1 1 1 (hq_d 1 1)]; ring
  have hmul_eq : (hU z).mulVec lhs = (hU z).mulVec rhs := by
    ext m
    rw [hhU_mul_lhs m]
    have hqΓ0 := hq_mul_Γ₂ 0
    have hqΓ1 := hq_mul_Γ₂ 1
    simp only [Fin.sum_univ_two, hp2_qsym 0, hp2_qsym 1, hq01] at hqΓ0 hqΓ1
    fin_cases m <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, hp_entry]
        simp only [hU, opticalUnitMetric3, opticalWarpedMetric3, rhs, u₂,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        dsimp [p, u₂] at hqΓ0 hqΓ1 hq01 hdβ ⊢
        try simp_rw [hq01]
        try simp_rw [hdβ]
        linarith only [hqΓ0, hqΓ1]
  have hlhs_eq_rhs : lhs = rhs := by
    have := congr_arg (hU z)⁻¹.mulVec hmul_eq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
         Matrix.nonsing_inv_mul (hU z) hU_unit, Matrix.one_mulVec, Matrix.one_mulVec] at this
  exact ⟨congr_fun hlhs_eq_rhs 1, congr_fun hlhs_eq_rhs 2, congr_fun hlhs_eq_rhs 0⟩

/-- **Optical-to-`3D` Null Pre-Geodesic Lift** (Radu `(4.50)`):
if `c : ℝ → ℝ²` is a `q`-geodesic at `t₀` (`ac + Γ(q)(vc, vc) = 0`) with constant speed `k`
satisfying `k ^ 2 = quadForm2 (q (c t₀)) (vc t₀)` and `ϕ : ℝ → ℝ` solves
`ϕ'(t) = k - (β_0(c t) vc_0(t) + β_1(c t) vc_1(t))` near `t₀`, then `z(t) = ![ϕ t, c t 0, c t 1]`
is an `opticalWarpedMetric3 ρ_sq β q`-null pre-geodesic at `t₀` when `dβ = 0` at `c t₀`. -/
lemma opticalWarpedMetric3_null_pregeodesic
    {ρ_sq : Vec2 → ℝ} {β : Fin 2 → Vec2 → ℝ} {q : Sym2Field2}
    {c vc : ℝ → Vec2} {ac : Vec2} {ϕ : ℝ → ℝ} {k t₀ : ℝ}
    (hρ_pos : 0 < ρ_sq (c t₀))
    (hρ_d : DifferentiableAt ℝ ρ_sq (c t₀))
    (hβ_d : ∀ a : Fin 2, DifferentiableAt ℝ (β a) (c t₀))
    (hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q p a b) (c t₀))
    (hq_symm_nhds : ∀ᶠ w in 𝓝 (c t₀), (q w).IsSymm)
    (hq_det : IsUnit (q (c t₀)).det)
    (hdβ : pderiv2 0 (β 1) (c t₀) = pderiv2 1 (β 0) (c t₀))
    (hc_hd : ∀ᶠ t in 𝓝 t₀, ∀ a : Fin 2, HasDerivAt (fun r => c r a) (vc t a) t)
    (hvc_hd : ∀ a : Fin 2, HasDerivAt (fun r => vc r a) (ac a) t₀)
    (hc_geod : ∀ d : Fin 2,
      ac d + ∑ a : Fin 2, ∑ b : Fin 2,
        christoffel2 q (c t₀) d a b * vc t₀ a * vc t₀ b = 0)
    (hk_sq : k ^ 2 = quadForm2 (q (c t₀)) (vc t₀))
    (hϕ_hd : HasDerivAt ϕ (k - (β 0 (c t₀) * vc t₀ 0 + β 1 (c t₀) * vc t₀ 1)) t₀) :
    let z : ℝ → Vec3 := fun t => ![ϕ t, c t 0, c t 1]
    let vz : Vec3 := ![k - (β 0 (c t₀) * vc t₀ 0 + β 1 (c t₀) * vc t₀ 1), vc t₀ 0, vc t₀ 1]
    let aϕ : ℝ :=
      -((∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β b) (c t₀) * vc t₀ a * vc t₀ b) +
        (β 0 (c t₀) * ac 0 + β 1 (c t₀) * ac 1))
    let az : Vec3 := ![aϕ, ac 0, ac 1]
    (∀ i : Fin 3, HasDerivAt (fun r => z r i) (vz i) t₀) ∧
    HasDerivAt (fun t => k - (β 0 (c t) * vc t 0 + β 1 (c t) * vc t 1)) aϕ t₀ ∧
    quadForm3 (opticalWarpedMetric3 ρ_sq β q (z t₀)) vz = 0 ∧
    ∃ κ : ℝ, ∀ m : Fin 3,
      az m + ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (opticalWarpedMetric3 ρ_sq β q) (z t₀) m i j * vz i * vz j =
          κ * vz m := by
  intro z vz aϕ az
  have hpr_zt0 : projYS3 (z t₀) = c t₀ := by
    ext a; fin_cases a <;> rfl
  have hz_hd0 : ∀ i : Fin 3, HasDerivAt (fun r => z r i) (vz i) t₀ := by
    intro i
    fin_cases i
    · exact hϕ_hd
    · exact hc_hd.self_of_nhds 0
    · exact hc_hd.self_of_nhds 1
  have haϕ_hd : HasDerivAt (fun t => k - (β 0 (c t) * vc t 0 + β 1 (c t) * vc t 1)) aϕ t₀ := by
    have hβ_comp : ∀ b : Fin 2,
        HasDerivAt (fun t => β b (c t))
          (∑ a : Fin 2, pderiv2 a (β b) (c t₀) * vc t₀ a) t₀ := by
      intro b
      have hcd : HasFDerivAt (β b) (fderiv ℝ (β b) (c t₀)) (c t₀) := (hβ_d b).hasFDerivAt
      have hcurve : HasDerivAt c (vc t₀) t₀ := by
        have hc_eq : c = fun t => (c t 0) • basisVec2 0 + (c t 1) • basisVec2 1 := by
          ext t a; fin_cases a <;> simp [basisVec2]
        have hv_eq : vc t₀ = (vc t₀ 0) • basisVec2 0 + (vc t₀ 1) • basisVec2 1 := by
          ext a; fin_cases a <;> simp [basisVec2]
        rw [hc_eq, hv_eq]
        exact ((hc_hd.self_of_nhds 0).smul_const (basisVec2 0)).add
          ((hc_hd.self_of_nhds 1).smul_const (basisVec2 1))
      have hc0 := hcd.comp_hasDerivAt t₀ hcurve
      refine hc0.congr_deriv ?_
      rw [fderiv_apply_eq_sum_pderiv2 (β b) (c t₀) (vc t₀)]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hsum := ((hβ_comp 0).fun_mul (hvc_hd 0)).add ((hβ_comp 1).fun_mul (hvc_hd 1))
    refine ((hasDerivAt_const t₀ k).sub hsum).congr_deriv ?_
    dsimp [aϕ]
    simp only [Fin.sum_univ_two]; ring
  have hnull_U : quadForm3 (opticalUnitMetric3 β q (z t₀)) vz = 0 := by
    change quadForm3 (opticalWarpedMetric3 (fun _ => 1) β q (z t₀)) vz = 0
    rw [opticalWarpedMetric3_quadForm, hpr_zt0]
    have hσ : vz 0 + β 0 (c t₀) * vz 1 + β 1 (c t₀) * vz 2 = k := by
      dsimp [vz]; ring
    have hv2 : (![vz 1, vz 2] : Vec2) = vc t₀ := by ext a; fin_cases a <;> rfl
    rw [hσ, hv2, ← hk_sq]; ring
  have hnull_W : quadForm3 (opticalWarpedMetric3 ρ_sq β q (z t₀)) vz = 0 := by
    rw [opticalWarpedMetric3_quadForm, hpr_zt0]
    have hσ : vz 0 + β 0 (c t₀) * vz 1 + β 1 (c t₀) * vz 2 = k := by
      dsimp [vz]; ring
    have hv2 : (![vz 1, vz 2] : Vec2) = vc t₀ := by ext a; fin_cases a <;> rfl
    rw [hσ, hv2, ← hk_sq]; ring
  -- First verify `az + Γ(opticalUnitMetric3 β q)(vz, vz) = 0`
  have hβ_dz : ∀ a : Fin 2, DifferentiableAt ℝ (β a) (projYS3 (z t₀)) := by
    rw [hpr_zt0]; exact hβ_d
  have hq_dz : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q p a b) (projYS3 (z t₀)) := by
    rw [hpr_zt0]; exact hq_d
  have hq_sym_z : ∀ᶠ w in 𝓝 (projYS3 (z t₀)), (q w).IsSymm := by
    rw [hpr_zt0]; exact hq_symm_nhds
  have hq_det_z : IsUnit (q (projYS3 (z t₀))).det := by
    rw [hpr_zt0]; exact hq_det
  have hdβ_z : pderiv2 0 (β 1) (projYS3 (z t₀)) = pderiv2 1 (β 0) (projYS3 (z t₀)) := by
    rw [hpr_zt0]; exact hdβ
  obtain ⟨hΓ1, hΓ2, hΓ0⟩ :=
    christoffel3_opticalUnitMetric3_quad hβ_dz hq_dz hq_sym_z hq_det_z hdβ_z vz
  have hv2_eq : (![vz 1, vz 2] : Vec2) = vc t₀ := by ext a; fin_cases a <;> rfl
  simp only [hpr_zt0, hv2_eq] at hΓ1 hΓ2 hΓ0
  have hunit_geod : ∀ m : Fin 3,
      az m + ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (opticalUnitMetric3 β q) (z t₀) m i j * vz i * vz j = 0 := by
    intro m
    have hg0 := hc_geod 0
    have hg1 := hc_geod 1
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hΓ0]; dsimp [az, aϕ]
      linear_combination -(β 0 (c t₀)) * hg0 - (β 1 (c t₀)) * hg1
    · rw [hΓ1]; dsimp [az]; exact hg0
    · rw [hΓ2]; dsimp [az]; exact hg1
  -- Conformal rescaling `opticalWarpedMetric3 ρ_sq β q = (ρ_sq ∘ projYS3) • opticalUnitMetric3 β q`
  let φ : Vec3 → ℝ := fun w => ρ_sq (projYS3 w)
  have hW_eq : opticalWarpedMetric3 ρ_sq β q = fun w => φ w • opticalUnitMetric3 β q w := by
    ext w : 1; exact opticalWarpedMetric3_eq_smul ρ_sq β q w
  have hφ_ne : φ (z t₀) ≠ 0 := ne_of_gt (by dsimp [φ]; rw [hpr_zt0]; exact hρ_pos)
  let L_ys : Vec3 →L[ℝ] Vec2 := ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.succ
  have hys_pt : ∀ w : Vec3, projYS3 w = L_ys w := by
    intro w; ext a; fin_cases a <;> rfl
  have hLz : L_ys (z t₀) = c t₀ := by rw [← hys_pt (z t₀), hpr_zt0]
  have hL_d : ∀ {g : Vec2 → ℝ}, DifferentiableAt ℝ g (c t₀) →
      DifferentiableAt ℝ (fun w => g (projYS3 w)) (z t₀) := by
    intro g hg
    have heq : (fun w => g (projYS3 w)) = g ∘ L_ys := by ext w; dsimp; rw [hys_pt w]
    rw [heq]
    refine DifferentiableAt.comp (z t₀) ?_ L_ys.differentiableAt
    rwa [hLz]
  have hφ_d : DifferentiableAt ℝ φ (z t₀) := hL_d hρ_d
  have hhU_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w => opticalUnitMetric3 β q w i j) (z t₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [opticalUnitMetric3, opticalWarpedMetric3] <;>
      try simp only [one_mul, neg_one_mul]
    · exact differentiableAt_const (-1 : ℝ)
    · exact hL_d (hβ_d 0).neg
    · exact hL_d (hβ_d 1).neg
    · exact hL_d (hβ_d 0).neg
    · exact hL_d ((hq_d 0 0).sub ((hβ_d 0).fun_mul (hβ_d 0)))
    · exact hL_d ((hq_d 0 1).sub ((hβ_d 0).fun_mul (hβ_d 1)))
    · exact hL_d (hβ_d 1).neg
    · exact hL_d ((hq_d 1 0).sub ((hβ_d 1).fun_mul (hβ_d 0)))
    · exact hL_d ((hq_d 1 1).sub ((hβ_d 1).fun_mul (hβ_d 1)))
  have hhU_symm : (opticalUnitMetric3 β q (z t₀)).IsSymm := by
    have hq01 : q (c t₀) 1 0 = q (c t₀) 0 1 := by
      have := congr_fun (congr_fun hq_symm_nhds.self_of_nhds 0) 1
      simpa [Matrix.transpose_apply] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opticalUnitMetric3, opticalWarpedMetric3, hpr_zt0, hq01, mul_comm]
  obtain ⟨hU_det_raw, _⟩ :=
    @opticalWarpedMetric3_inv 1 (β 0 (c t₀)) (β 1 (c t₀)) one_ne_zero (q (c t₀))
      hq_symm_nhds.self_of_nhds hq_det
  have hhU_det : IsUnit (opticalUnitMetric3 β q (z t₀)).det := by
    change IsUnit (opticalWarpedMetric3 (fun _ => 1) β q (z t₀)).det
    dsimp [opticalWarpedMetric3] at hU_det_raw ⊢
    rw [hpr_zt0]
    exact hU_det_raw
  refine ⟨hz_hd0, haϕ_hd, hnull_W, ⟨dirDeriv3 φ (z t₀) vz / φ (z t₀), fun m => ?_⟩⟩
  rw [hW_eq]
  simp_rw [fun i j => christoffel3_conformal_smul hφ_ne hφ_d hhU_d hhU_symm hhU_det m i j]
  have hconf_sum :
      az m + (∑ i : Fin 3, ∑ j : Fin 3,
        (christoffel3 (opticalUnitMetric3 β q) (z t₀) m i j +
          (1 / (2 * φ (z t₀))) *
            ((if m = j then pderiv3 i φ (z t₀) else 0) +
             (if m = i then pderiv3 j φ (z t₀) else 0) -
             opticalUnitMetric3 β q (z t₀) i j *
               ∑ l : Fin 3, (opticalUnitMetric3 β q (z t₀))⁻¹ m l * pderiv3 l φ (z t₀))) *
          vz i * vz j) =
      (az m + ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (opticalUnitMetric3 β q) (z t₀) m i j * vz i * vz j) +
      (dirDeriv3 φ (z t₀) vz / φ (z t₀)) * vz m -
      (1 / (2 * φ (z t₀))) * (quadForm3 (opticalUnitMetric3 β q (z t₀)) vz) *
        (∑ l : Fin 3, (opticalUnitMetric3 β q (z t₀))⁻¹ m l * pderiv3 l φ (z t₀)) := by
    unfold dirDeriv3 quadForm3 bilinForm3
    fin_cases m <;>
      · simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, ↓reduceIte]
        ring
  rw [hconf_sum, hunit_geod m, hnull_U]
  ring

/-- **Optical-to-`3D` Null Graph Hessian Identity** (Radu Lemma 3.2 `(3.15)–(3.18)` & `(4.79)`):
for any `C²` graph `s = w(y)` near `y₀` and any `opticalWarpedMetric3 ρ_sq β q`-null vector `u`
tangent to `{s = w(y)}` at `z₀ = ![ϕ₀, y₀, w y₀]` (`u 2 = w'(y₀) * u 1`) where `dβ = 0`,
`covHessian3 (opticalWarpedMetric3 ρ_sq β q) (fun z => z 2 - w (z 1)) z₀ u u =
  -(u 1) ^ 2 * (deriv (deriv w) y₀ - optGraphGeodRHS q y₀ (w y₀) (deriv w y₀))`. -/
lemma covHessian3_opticalWarpedMetric3_graph_eq
    {ρ_sq : Vec2 → ℝ} {β : Fin 2 → Vec2 → ℝ} {q : Sym2Field2}
    {w : ℝ → ℝ} {ϕ₀ y₀ : ℝ}
    (hw_cd : ContDiffAt ℝ 2 w y₀)
    (hρ_pos : 0 < ρ_sq ![y₀, w y₀])
    (hρ_d : DifferentiableAt ℝ ρ_sq ![y₀, w y₀])
    (hβ_d : ∀ a : Fin 2, DifferentiableAt ℝ (β a) ![y₀, w y₀])
    (hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q p a b) ![y₀, w y₀])
    (hq_symm_nhds : ∀ᶠ p in 𝓝 (![y₀, w y₀] : Vec2), (q p).IsSymm)
    (hq_det : IsUnit (q ![y₀, w y₀]).det)
    (hdβ : pderiv2 0 (β 1) ![y₀, w y₀] = pderiv2 1 (β 0) ![y₀, w y₀])
    {u : Vec3}
    (htan : u 2 = deriv w y₀ * u 1)
    (hnull : quadForm3 (opticalWarpedMetric3 ρ_sq β q ![ϕ₀, y₀, w y₀]) u = 0) :
    covHessian3 (opticalWarpedMetric3 ρ_sq β q) (fun z => z 2 - w (z 1))
        ![ϕ₀, y₀, w y₀] u u =
      -(u 1) ^ 2 *
        (deriv (deriv w) y₀ - optGraphGeodRHS q y₀ (w y₀) (deriv w y₀)) := by
  let z₀ : Vec3 := ![ϕ₀, y₀, w y₀]
  let p₀ : Vec2 := ![y₀, w y₀]
  have hpz : projYS3 z₀ = p₀ := by ext a; fin_cases a <;> rfl
  let F : Vec3 → ℝ := fun z => z 2 - w (z 1)
  have hw_cd1 : ContDiffAt ℝ 1 w y₀ := hw_cd.of_le one_le_two
  have hw_d : DifferentiableAt ℝ w y₀ := hw_cd1.differentiableAt one_ne_zero
  have hdw_d : DifferentiableAt ℝ (deriv w) y₀ := by
    have hd_eq : deriv w = fun y => fderiv ℝ w y 1 := rfl
    rw [hd_eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp y₀
      (hw_cd.fderiv_right (m := 1) (by norm_num)))).differentiableAt one_ne_zero
  have hev_wd : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ w y := by
    filter_upwards [hw_cd1.eventually (by simp)] with y hy
    exact hy.differentiableAt one_ne_zero
  -- First and second partial derivatives of `F(z) = z 2 - w (z 1)`
  have hpF_ev :
      (pderiv3 0 F =ᶠ[𝓝 z₀] fun _ => 0) ∧
      (pderiv3 1 F =ᶠ[𝓝 z₀] fun z => -deriv w (z 1)) ∧
      (pderiv3 2 F =ᶠ[𝓝 z₀] fun _ => 1) := by
    have hnhds : ((coordCLM3 1) ⁻¹' {y | DifferentiableAt ℝ w y}) ∈ 𝓝 z₀ :=
      (coordCLM3 1).continuous.continuousAt.preimage_mem_nhds hev_wd
    have h1 : ∀ z : Vec3, DifferentiableAt ℝ w (z 1) →
        HasFDerivAt F (coordCLM3 2 - (deriv w (z 1)) • coordCLM3 1) z := by
      intro z hzd
      have hwc : HasFDerivAt (w ∘ coordCLM3 1) ((deriv w (z 1)) • coordCLM3 1) z :=
        hzd.hasDerivAt.comp_hasFDerivAt z (coordCLM3 1).hasFDerivAt
      exact (coordCLM3 2).hasFDerivAt.sub hwc
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hnhds] with z hzd
      unfold pderiv3; rw [(h1 z hzd).fderiv]
      simp [coordCLM3, basisVec3]
    · filter_upwards [hnhds] with z hzd
      unfold pderiv3; rw [(h1 z hzd).fderiv]
      simp [coordCLM3, basisVec3]
    · filter_upwards [hnhds] with z hzd
      unfold pderiv3; rw [(h1 z hzd).fderiv]
      simp [coordCLM3, basisVec3]
  have hpF0 : pderiv3 0 F z₀ = 0 := hpF_ev.1.self_of_nhds
  have hpF1 : pderiv3 1 F z₀ = -deriv w y₀ := hpF_ev.2.1.self_of_nhds
  have hpF2 : pderiv3 2 F z₀ = 1 := hpF_ev.2.2.self_of_nhds
  have htan_dir : dirDeriv3 F z₀ u = 0 := by
    unfold dirDeriv3
    simp only [Fin.sum_univ_three, hpF0, hpF1, hpF2, htan]
    ring
  have hppF : ∀ i j : Fin 3,
      pderiv3 i (pderiv3 j F) z₀ =
        if i = 1 ∧ j = 1 then -deriv (deriv w) y₀ else 0 := by
    intro i j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [pderiv3_eq_of_eventuallyEq hpF_ev.1, pderiv3_const]
      fin_cases i <;> simp
    · rw [pderiv3_eq_of_eventuallyEq hpF_ev.2.1]
      have hd_comp : HasFDerivAt ((-deriv w) ∘ coordCLM3 1)
          (-(deriv (deriv w) y₀ • coordCLM3 1)) z₀ :=
        (hdw_d.neg.hasDerivAt.comp_hasFDerivAt z₀ (coordCLM3 1).hasFDerivAt).congr_fderiv
          (by ext z; simp)
      change pderiv3 i ((-deriv w) ∘ coordCLM3 1) z₀ = _
      unfold pderiv3; rw [hd_comp.fderiv]
      fin_cases i <;> simp [coordCLM3, basisVec3]
    · rw [pderiv3_eq_of_eventuallyEq hpF_ev.2.2, pderiv3_const]
      fin_cases i <;> simp
  -- Conformal reduction of `covHessian3` from `opticalWarpedMetric3` to `opticalUnitMetric3`
  let φ : Vec3 → ℝ := fun z => ρ_sq (projYS3 z)
  have hW_eq : opticalWarpedMetric3 ρ_sq β q = fun z => φ z • opticalUnitMetric3 β q z := by
    ext z : 1; exact opticalWarpedMetric3_eq_smul ρ_sq β q z
  have hφ_ne : φ z₀ ≠ 0 := ne_of_gt (by dsimp [φ]; rw [hpz]; exact hρ_pos)
  have hnull_U : quadForm3 (opticalUnitMetric3 β q z₀) u = 0 := by
    rw [opticalWarpedMetric3_quadForm, hpz] at hnull
    have h0 := (mul_eq_zero.mp hnull).resolve_left (ne_of_gt hρ_pos)
    change quadForm3 (opticalWarpedMetric3 (fun _ => 1) β q z₀) u = 0
    rw [opticalWarpedMetric3_quadForm, hpz, one_mul]
    exact h0
  let L_ys : Vec3 →L[ℝ] Vec2 := ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.succ
  have hys_pt : ∀ z : Vec3, projYS3 z = L_ys z := by
    intro z; ext a; fin_cases a <;> rfl
  have hLz : L_ys z₀ = p₀ := by rw [← hys_pt z₀, hpz]
  have hL_d : ∀ {g : Vec2 → ℝ}, DifferentiableAt ℝ g p₀ →
      DifferentiableAt ℝ (fun z => g (projYS3 z)) z₀ := by
    intro g hg
    have heq : (fun z => g (projYS3 z)) = g ∘ L_ys := by ext z; dsimp; rw [hys_pt z]
    rw [heq]
    refine DifferentiableAt.comp z₀ ?_ L_ys.differentiableAt
    rwa [hLz]
  have hφ_d : DifferentiableAt ℝ φ z₀ := hL_d hρ_d
  have hhU_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun z => opticalUnitMetric3 β q z i j) z₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [opticalUnitMetric3, opticalWarpedMetric3] <;>
      try simp only [one_mul, neg_one_mul]
    · exact differentiableAt_const (-1 : ℝ)
    · exact hL_d (hβ_d 0).neg
    · exact hL_d (hβ_d 1).neg
    · exact hL_d (hβ_d 0).neg
    · exact hL_d ((hq_d 0 0).sub ((hβ_d 0).fun_mul (hβ_d 0)))
    · exact hL_d ((hq_d 0 1).sub ((hβ_d 0).fun_mul (hβ_d 1)))
    · exact hL_d (hβ_d 1).neg
    · exact hL_d ((hq_d 1 0).sub ((hβ_d 1).fun_mul (hβ_d 0)))
    · exact hL_d ((hq_d 1 1).sub ((hβ_d 1).fun_mul (hβ_d 1)))
  have hhU_symm : (opticalUnitMetric3 β q z₀).IsSymm := by
    have hq01 : q p₀ 1 0 = q p₀ 0 1 := by
      have := congr_fun (congr_fun hq_symm_nhds.self_of_nhds 0) 1
      simpa [Matrix.transpose_apply] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opticalUnitMetric3, opticalWarpedMetric3, hpz, hq01, mul_comm]
  obtain ⟨hU_det_raw, _⟩ :=
    @opticalWarpedMetric3_inv 1 (β 0 p₀) (β 1 p₀) one_ne_zero (q p₀)
      hq_symm_nhds.self_of_nhds hq_det
  have hhU_det : IsUnit (opticalUnitMetric3 β q z₀).det := by
    change IsUnit (opticalWarpedMetric3 (fun _ => 1) β q z₀).det
    dsimp [opticalWarpedMetric3] at hU_det_raw ⊢
    rw [hpz]; exact hU_det_raw
  have hhess_conf :
      covHessian3 (opticalWarpedMetric3 ρ_sq β q) F z₀ u u =
        covHessian3 (opticalUnitMetric3 β q) F z₀ u u := by
    rw [hW_eq]
    unfold covHessian3
    simp_rw [fun k i j => christoffel3_conformal_smul hφ_ne hφ_d hhU_d hhU_symm hhU_det k i j]
    have hdiff :
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j F) z₀ -
            ∑ k : Fin 3,
              (christoffel3 (opticalUnitMetric3 β q) z₀ k i j +
                (1 / (2 * φ z₀)) *
                  ((if k = j then pderiv3 i φ z₀ else 0) +
                   (if k = i then pderiv3 j φ z₀ else 0) -
                   opticalUnitMetric3 β q z₀ i j *
                     ∑ l : Fin 3, (opticalUnitMetric3 β q z₀)⁻¹ k l * pderiv3 l φ z₀)) *
                pderiv3 k F z₀) * u i * u j) -
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j F) z₀ -
            ∑ k : Fin 3,
              christoffel3 (opticalUnitMetric3 β q) z₀ k i j * pderiv3 k F z₀) * u i * u j) =
        -(1 / φ z₀) * (dirDeriv3 φ z₀ u) * (dirDeriv3 F z₀ u) +
        (1 / (2 * φ z₀)) * (quadForm3 (opticalUnitMetric3 β q z₀) u) *
          (∑ k : Fin 3, (∑ l : Fin 3, (opticalUnitMetric3 β q z₀)⁻¹ k l * pderiv3 l φ z₀) *
            pderiv3 k F z₀) := by
      unfold dirDeriv3 quadForm3 bilinForm3
      simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
      ring
    have h0 : (-(1 / φ z₀) * (dirDeriv3 φ z₀ u) * (dirDeriv3 F z₀ u) +
        (1 / (2 * φ z₀)) * (quadForm3 (opticalUnitMetric3 β q z₀) u) *
          (∑ k : Fin 3, (∑ l : Fin 3, (opticalUnitMetric3 β q z₀)⁻¹ k l * pderiv3 l φ z₀) *
            pderiv3 k F z₀)) = 0 := by
      rw [htan_dir, hnull_U]; ring
    linarith only [hdiff, h0]
  rw [hhess_conf]
  -- Evaluate `covHessian3 (opticalUnitMetric3 β q) F z₀ u u` via `christoffel3_opticalUnitMetric3_quad`
  have hβ_dz : ∀ a : Fin 2, DifferentiableAt ℝ (β a) (projYS3 z₀) := by rw [hpz]; exact hβ_d
  have hq_dz : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q p a b) (projYS3 z₀) := by
    rw [hpz]; exact hq_d
  have hq_sym_z : ∀ᶠ p in 𝓝 (projYS3 z₀), (q p).IsSymm := by rw [hpz]; exact hq_symm_nhds
  have hq_det_z : IsUnit (q (projYS3 z₀)).det := by rw [hpz]; exact hq_det
  have hdβ_z : pderiv2 0 (β 1) (projYS3 z₀) = pderiv2 1 (β 0) (projYS3 z₀) := by
    rw [hpz]; exact hdβ
  obtain ⟨hΓ1, hΓ2, _⟩ :=
    christoffel3_opticalUnitMetric3_quad hβ_dz hq_dz hq_sym_z hq_det_z hdβ_z u
  simp only [hpz] at hΓ1 hΓ2
  have hp2_qsym : ∀ d : Fin 2,
      pderiv2 d (fun w => q w 1 0) p₀ = pderiv2 d (fun w => q w 0 1) p₀ := by
    intro d
    have hev : (fun w => q w 1 0) =ᶠ[𝓝 p₀] fun w => q w 0 1 := by
      filter_upwards [hq_symm_nhds] with w hw
      have := congr_fun (congr_fun hw 0) 1
      simpa [Matrix.transpose_apply] using this
    unfold pderiv2; rw [hev.fderiv_eq]
  have hΓ01_sym : ∀ c : Fin 2, christoffel2 q p₀ c 1 0 = christoffel2 q p₀ c 0 1 := by
    intro c; unfold christoffel2; simp only [hp2_qsym, Fin.sum_univ_two]; ring
  have hhess_split :
      covHessian3 (opticalUnitMetric3 β q) F z₀ u u =
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j F) z₀ * u i * u j) -
        (pderiv3 0 F z₀ *
          (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (opticalUnitMetric3 β q) z₀ 0 i j * u i * u j) +
         pderiv3 1 F z₀ *
          (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (opticalUnitMetric3 β q) z₀ 1 i j * u i * u j) +
         pderiv3 2 F z₀ *
          (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (opticalUnitMetric3 β q) z₀ 2 i j * u i * u j)) := by
    unfold covHessian3
    simp only [Fin.sum_univ_three]; ring
  rw [hhess_split, hpF0, hpF1, hpF2, hΓ1, hΓ2]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, hppF,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    htan, hΓ01_sym 0, hΓ01_sym 1]
  unfold optGraphGeodRHS
  dsimp [z₀, p₀]
  ring

/-- **Null-Hessian Comparison under Invariant Modification along a Circular Killing Field**
(Radu `(4.52)–(4.55)`, pages 41–42):
let `Z₃` satisfy `(3.34)` at `p` with `h_p(Z₃ p, Z₃ p) = -(ρ p)² < 0`, let `(E₀, E₁)` be an
`h_p`-orthonormal basis of `(Z₃ p)^⊥_{h_p}`, let `f` be `C²` at `p` with `Z₃ f(p) = 0`,
`(d²/dt²)|_{t=0} f(ψ t) ≥ 0` along a trajectory `ψ` of `Z₃` through `p`, and
`covHessian3 h f p V V < 0` on all nonzero `h_p`-null `V ∈ ker(df_p)`, and let `f̃` be `C²` near `p`
with `Z₃ f̃ ≡ 0` near `p` and `f̃(p + u₀ E₀ + u₁ E₁) = f(p + u₀ E₀ + u₁ E₁)` near `0 ∈ ℝ²`.
Then `df̃_p = df_p` and `covHessian3 h f̃ p U U < 0` for every nonzero `h_p`-null `U ∈ ker(df̃_p)`. -/
lemma null_hessian_invariant_modification3
    {h : Sym2Field3} {Z₃ : VecField3} {ρ : Vec3 → ℝ} {p : Vec3}
    (hh_symm_nhds : ∀ᶠ q in 𝓝 p, (h q).IsSymm)
    (hρ_pos : 0 < ρ p)
    (hZ_norm : quadForm3 (h p) (Z₃ p) = -(ρ p) ^ 2)
    (hZ_cd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => Z₃ q i) p)
    (hcovZ : ∀ v : Vec3,
      covDerivAlongVec3 h v Z₃ p =
        (dirDeriv3 ρ p v / ρ p) • Z₃ p -
        (bilinForm3 (h p) v (Z₃ p) / ρ p) • gradVec3 h ρ p)
    {E : Fin 2 → Vec3}
    (hE_orthZ : ∀ a : Fin 2, bilinForm3 (h p) (Z₃ p) (E a) = 0)
    (hE_gram : ∀ a b : Fin 2, bilinForm3 (h p) (E a) (E b) = if a = b then 1 else 0)
    {ψ dψ : ℝ → Vec3} {aψ : Vec3}
    (hψ0 : ψ 0 = p)
    (hψ_hd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 3, HasDerivAt (fun r => ψ r i) (dψ t i) t)
    (hdψ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), dψ t = Z₃ (ψ t))
    (hdψ_hd : ∀ i : Fin 3, HasDerivAt (fun r => dψ r i) (aψ i) 0)
    {f f_inv : Vec3 → ℝ}
    (hf_cd : ContDiffAt ℝ 2 f p)
    (hfinv_cd : ContDiffAt ℝ 2 f_inv p)
    (hZf0 : dirDeriv3 f p (Z₃ p) = 0)
    (hZZf_nn : 0 ≤ deriv (fun t => deriv (fun r => f (ψ r)) t) 0)
    (hf_null_neg : ∀ V : Vec3, V ≠ 0 → dirDeriv3 f p V = 0 → quadForm3 (h p) V = 0 →
      covHessian3 h f p V V < 0)
    (hfinv_Z : ∀ᶠ q in 𝓝 p, dirDeriv3 f_inv q (Z₃ q) = 0)
    (hfinv_slice : ∀ᶠ u : Vec2 in 𝓝 0,
      f_inv (p + u 0 • E 0 + u 1 • E 1) = f (p + u 0 • E 0 + u 1 • E 1)) :
    (∀ k : Fin 3, pderiv3 k f_inv p = pderiv3 k f p) ∧
    (∀ U : Vec3, U ≠ 0 → dirDeriv3 f_inv p U = 0 → quadForm3 (h p) U = 0 →
      covHessian3 h f_inv p U U < 0) := by
  have hh_symm : (h p).IsSymm := hh_symm_nhds.self_of_nhds
  have hρ_ne : ρ p ≠ 0 := ne_of_gt hρ_pos
  have hρ2_pos : 0 < (ρ p) ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_ne : (ρ p) ^ 2 ≠ 0 := ne_of_gt hρ2_pos
  have hhp_sym : ∀ u v : Vec3, bilinForm3 (h p) u v = bilinForm3 (h p) v u := by
    intro u v
    have h1 : ∀ i j : Fin 3, h p j i = h p i j := fun i j => by
      have := congr_fun (congr_fun hh_symm i) j
      simpa [Matrix.transpose_apply] using this
    unfold bilinForm3
    simp only [Fin.sum_univ_three, h1]; ring
  -- Orthogonal expansion in the basis `(Z₃ p, E 0, E 1)` of `(ℝ³, h p)`
  have hbasis_span : ∀ v : Vec3,
      v = (-(bilinForm3 (h p) (Z₃ p) v / (ρ p) ^ 2)) • Z₃ p +
          (bilinForm3 (h p) (E 0) v) • E 0 +
          (bilinForm3 (h p) (E 1) v) • E 1 := by
    -- Three `h p`-orthogonal vectors `(Z₃ p, E 0, E 1)` with nonzero `h p`-norms are linearly
    -- independent in `ℝ³` (`dim = 3`), so `v - proj(v)` is `h p`-orthogonal to a basis of `ℝ³`
    -- and even simpler: if `c_Z • Z₃ p + c_0 • E 0 + c_1 • E 1 = 0`, pairing with `Z₃ p, E 0, E 1`
    -- under `bilinForm3 (h p)` gives `c_Z = c_0 = c_1 = 0`, so the `3 × 3` column matrix `B` is invertible!
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
      match j with
      | 0 => Z₃ p i
      | 1 => E 0 i
      | 2 => E 1 i
    have hB_ker : ∀ c : Vec3, B.mulVec c = 0 → c = 0 := by
      intro c hc
      have hvec : c 0 • Z₃ p + c 1 • E 0 + c 2 • E 1 = 0 := by
        ext i
        have hi := congr_fun hc i
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
      have hpair : ∀ w : Vec3,
          bilinForm3 (h p) w (c 0 • Z₃ p + c 1 • E 0 + c 2 • E 1) = 0 := by
        intro w; rw [hvec]; unfold bilinForm3; simp
      have hbilin_lin : ∀ w : Vec3,
          bilinForm3 (h p) w (c 0 • Z₃ p + c 1 • E 0 + c 2 • E 1) =
            c 0 * bilinForm3 (h p) w (Z₃ p) +
            c 1 * bilinForm3 (h p) w (E 0) +
            c 2 * bilinForm3 (h p) w (E 1) := by
        intro w; unfold bilinForm3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      have hc0 : c 0 = 0 := by
        have h0 := hpair (Z₃ p)
        rw [hbilin_lin (Z₃ p)] at h0
        change c 0 * quadForm3 (h p) (Z₃ p) + c 1 * bilinForm3 (h p) (Z₃ p) (E 0) +
          c 2 * bilinForm3 (h p) (Z₃ p) (E 1) = 0 at h0
        rw [hZ_norm, hE_orthZ 0, hE_orthZ 1] at h0
        simp only [mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hρ2_ne)
      have hc1 : c 1 = 0 := by
        have h1 := hpair (E 0)
        rw [hbilin_lin (E 0), hhp_sym (E 0) (Z₃ p), hE_orthZ 0, hE_gram 0 0, hE_gram 0 1] at h1
        simpa using h1
      have hc2 : c 2 = 0 := by
        have h2 := hpair (E 1)
        rw [hbilin_lin (E 1), hhp_sym (E 1) (Z₃ p), hE_orthZ 1, hE_gram 1 0, hE_gram 1 1] at h2
        simpa using h2
      ext j; fin_cases j <;> assumption
    have hB_det : IsUnit B.det :=
      (Matrix.isUnit_iff_isUnit_det B).mp
        ((Matrix.mulVec_injective_iff_isUnit (A := B)).mp fun c₁ c₂ h12 => by
          have hsub : B.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
          exact sub_eq_zero.mp (hB_ker _ hsub))
    intro v
    let c : Vec3 := B⁻¹.mulVec v
    have hv_eq : B.mulVec c = v := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec]
    have hv_comb : v = c 0 • Z₃ p + c 1 • E 0 + c 2 • E 1 := by
      ext i
      have hi := (congr_fun hv_eq i).symm
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
    have hbilin_v : ∀ w : Vec3,
        bilinForm3 (h p) w v =
          c 0 * bilinForm3 (h p) w (Z₃ p) +
          c 1 * bilinForm3 (h p) w (E 0) +
          c 2 * bilinForm3 (h p) w (E 1) := by
      intro w
      conv_lhs => rw [hv_comb]
      unfold bilinForm3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; ring
    have hc0_val : c 0 = -(bilinForm3 (h p) (Z₃ p) v / (ρ p) ^ 2) := by
      have h0 := hbilin_v (Z₃ p)
      change bilinForm3 (h p) (Z₃ p) v =
        c 0 * quadForm3 (h p) (Z₃ p) + c 1 * bilinForm3 (h p) (Z₃ p) (E 0) +
          c 2 * bilinForm3 (h p) (Z₃ p) (E 1) at h0
      rw [hZ_norm, hE_orthZ 0, hE_orthZ 1] at h0
      field_simp [hρ2_ne]
      linarith only [h0]
    have hc1_val : c 1 = bilinForm3 (h p) (E 0) v := by
      have h1 := hbilin_v (E 0)
      rw [hhp_sym (E 0) (Z₃ p), hE_orthZ 0, hE_gram 0 0, hE_gram 0 1] at h1
      simpa using h1.symm
    have hc2_val : c 2 = bilinForm3 (h p) (E 1) v := by
      have h2 := hbilin_v (E 1)
      rw [hhp_sym (E 1) (Z₃ p), hE_orthZ 1, hE_gram 1 0, hE_gram 1 1] at h2
      simpa using h2.symm
    rw [← hc0_val, ← hc1_val, ← hc2_val]
    exact hv_comb
  -- 1. Show `df_inv(p) = df(p)`
  have hf_d : DifferentiableAt ℝ f p := (hf_cd.of_le one_le_two).differentiableAt one_ne_zero
  have hfinv_d : DifferentiableAt ℝ f_inv p := (hfinv_cd.of_le one_le_two).differentiableAt one_ne_zero
  let S_map : Vec2 → Vec3 := fun u => p + u 0 • E 0 + u 1 • E 1
  have hS0 : S_map 0 = p := by dsimp [S_map]; simp
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S_map := by
    refine contDiff_pi.mpr fun i => ?_
    have hfn : (fun u : Vec2 => S_map u i) =
        fun u : Vec2 => p i + coordCLM2 0 u * E 0 i + coordCLM2 1 u * E 1 i := by
      ext u; simp [S_map]
    rw [hfn]
    exact (contDiff_const.add ((coordCLM2 0).contDiff.mul contDiff_const)).add
      ((coordCLM2 1).contDiff.mul contDiff_const)
  have hdir_E : ∀ a : Fin 2, dirDeriv3 f_inv p (E a) = dirDeriv3 f p (E a) := by
    intro a
    have hline_ev : (fun τ : ℝ => f_inv (S_map (τ • basisVec2 a))) =ᶠ[𝓝 0]
        fun τ : ℝ => f (S_map (τ • basisVec2 a)) := by
      have hc : ContinuousAt (fun τ : ℝ => τ • basisVec2 a) 0 := by
        refine continuousAt_pi.mpr fun b => ?_
        have hfn : (fun τ : ℝ => (τ • basisVec2 a) b) = fun τ : ℝ => τ * basisVec2 a b := rfl
        rw [hfn]
        exact (continuous_id.mul continuous_const).continuousAt
      have h0 : (0 : ℝ) • basisVec2 a = 0 := zero_smul ℝ _
      rw [← h0] at hfinv_slice
      exact hc.eventually hfinv_slice
    have hcurve : ∀ i : Fin 3,
        HasDerivAt (fun τ : ℝ => S_map (τ • basisVec2 a) i) (E a i) 0 := by
      intro i
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have hfn : (fun τ : ℝ => S_map (τ • basisVec2 0) i) = fun τ : ℝ => p i + τ * E 0 i := by
          ext τ; simp [S_map, basisVec2]
        rw [hfn]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E 0 i)).const_add (p i)
      · have hfn : (fun τ : ℝ => S_map (τ • basisVec2 1) i) = fun τ : ℝ => p i + τ * E 1 i := by
          ext τ; simp [S_map, basisVec2]
        rw [hfn]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E 1 i)).const_add (p i)
    have h0_eq : S_map ((0 : ℝ) • basisVec2 a) = p := by rw [zero_smul]; exact hS0
    have hd1 : HasDerivAt (fun τ : ℝ => f_inv (S_map (τ • basisVec2 a)))
        (dirDeriv3 f_inv p (E a)) 0 := by
      rw [← h0_eq] at hfinv_d
      have h := hasDerivAt_comp_vec3 hfinv_d hcurve
      rwa [h0_eq] at h
    have hd2 : HasDerivAt (fun τ : ℝ => f (S_map (τ • basisVec2 a)))
        (dirDeriv3 f p (E a)) 0 := by
      rw [← h0_eq] at hf_d
      have h := hasDerivAt_comp_vec3 hf_d hcurve
      rwa [h0_eq] at h
    exact (hd1.congr_of_eventuallyEq hline_ev.symm).unique hd2
  have hZfinv0 : dirDeriv3 f_inv p (Z₃ p) = 0 := hfinv_Z.self_of_nhds
  have hdf_eq_dir : ∀ v : Vec3, dirDeriv3 f_inv p v = dirDeriv3 f p v := by
    intro v
    have hdir_lin : ∀ (g : Vec3 → ℝ) (c0 c1 c2 : ℝ),
        dirDeriv3 g p (c0 • Z₃ p + c1 • E 0 + c2 • E 1) =
          c0 * dirDeriv3 g p (Z₃ p) + c1 * dirDeriv3 g p (E 0) + c2 * dirDeriv3 g p (E 1) := by
      intro g c0 c1 c2; unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    conv_lhs => rw [hbasis_span v]
    conv_rhs => rw [hbasis_span v]
    rw [hdir_lin f_inv, hdir_lin f, hZfinv0, hZf0, hdir_E 0, hdir_E 1]
  have hpderiv_eq : ∀ k : Fin 3, pderiv3 k f_inv p = pderiv3 k f p := by
    intro k
    have h := hdf_eq_dir (basisVec3 k)
    unfold dirDeriv3 basisVec3 at h
    simpa [ite_mul, one_mul, zero_mul] using h
  refine ⟨hpderiv_eq, ?_⟩
  -- 2. Compare `covHessian3 h f_inv p` and `covHessian3 h f p` on `span{E 0, E 1}`
  have hp2_slice : ∀ a b : Fin 2,
      covHessian3 h f_inv p (E a) (E b) = covHessian3 h f p (E a) (E b) := by
    intro a b
    have h2_eq : pderiv2 a (pderiv2 b (f_inv ∘ S_map)) 0 =
        pderiv2 a (pderiv2 b (f ∘ S_map)) 0 := by
      have hp1_ev : pderiv2 b (f_inv ∘ S_map) =ᶠ[𝓝 0] pderiv2 b (f ∘ S_map) := by
        filter_upwards [eventually_eventually_nhds.mpr hfinv_slice] with u hu
        have hu' : f_inv ∘ S_map =ᶠ[𝓝 u] f ∘ S_map := hu
        unfold pderiv2; rw [hu'.fderiv_eq]
      change fderiv ℝ (pderiv2 b (f_inv ∘ S_map)) 0 (basisVec2 a) =
        fderiv ℝ (pderiv2 b (f ∘ S_map)) 0 (basisVec2 a)
      rw [hp1_ev.fderiv_eq]
    have hexpand : ∀ (g : Vec3 → ℝ), ContDiffAt ℝ 2 g p →
        pderiv2 a (pderiv2 b (g ∘ S_map)) 0 =
          ∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j g) p * E a i * E b j := by
      intro g hg
      have hg_cd1 : ContDiffAt ℝ 1 g p := hg.of_le one_le_two
      have hev_gd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q := by
        filter_upwards [hg_cd1.eventually (by simp)] with q hq
        exact hq.differentiableAt one_ne_zero
      have hpg_d : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv3 j g) p := by
        intro j
        let evj : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
        exact (evj.contDiff.contDiffAt.comp p
          (hg.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hS_fd : ∀ u : Vec2,
          HasFDerivAt S_map
            ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1)) u := by
        intro u
        have hid : S_map = fun w : Vec2 => p + ((coordCLM2 0).smulRight (E 0) +
            (coordCLM2 1).smulRight (E 1)) w := by
          ext w i; simp [S_map]; ring
        rw [hid]
        simpa using (((coordCLM2 0).smulRight (E 0) +
          (coordCLM2 1).smulRight (E 1)).hasFDerivAt (x := u)).const_add p
      have hp1_g : pderiv2 b (g ∘ S_map) =ᶠ[𝓝 0]
          fun u => ∑ j : Fin 3, E b j * pderiv3 j g (S_map u) := by
        have hnhds : S_map ⁻¹' {q | DifferentiableAt ℝ g q} ∈ 𝓝 0 := by
          have hc : ContinuousAt S_map 0 := hS_cd.continuous.continuousAt
          rw [← hS0] at hev_gd
          exact hc.preimage_mem_nhds hev_gd
        filter_upwards [hnhds] with u hug
        unfold pderiv2
        have hcomp : HasFDerivAt (g ∘ S_map)
            ((fderiv ℝ g (S_map u)).comp
              ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1))) u :=
          hug.hasFDerivAt.comp u (hS_fd u)
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv3 g (S_map u)]
        have hEb : ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1)) (basisVec2 b) =
            E b := by
          fin_cases b <;> ext i <;> simp [coordCLM2, basisVec2]
        rw [hEb]
      change fderiv ℝ (pderiv2 b (g ∘ S_map)) 0 (basisVec2 a) = _
      rw [hp1_g.fderiv_eq]
      have hsum_fd : HasFDerivAt (fun u : Vec2 => ∑ j : Fin 3, E b j * pderiv3 j g (S_map u))
          (∑ j : Fin 3, E b j • ((fderiv ℝ (pderiv3 j g) p).comp
            ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1)))) 0 := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have h1 : HasFDerivAt (fun u => pderiv3 j g (S_map u))
            ((fderiv ℝ (pderiv3 j g) p).comp
              ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1))) 0 := by
          have hd0 : HasFDerivAt (pderiv3 j g) (fderiv ℝ (pderiv3 j g) p) (S_map 0) := by
            rw [hS0]; exact (hpg_d j).hasFDerivAt
          exact hd0.comp (0 : Vec2) (hS_fd 0)
        simpa using h1.const_mul (E b j)
      rw [hsum_fd.fderiv]
      have hEa : ((coordCLM2 0).smulRight (E 0) + (coordCLM2 1).smulRight (E 1)) (basisVec2 a) =
          E a := by
        fin_cases a <;> ext i <;> simp [coordCLM2, basisVec2]
      simp only [_root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, hEa, smul_eq_mul, fderiv_apply_eq_sum_pderiv3 _ p]
      change (∑ x : Fin 3, E b x * ∑ i : Fin 3, E a i * pderiv3 i (pderiv3 x g) p) = _
      simp only [Fin.sum_univ_three]; ring
    rw [hexpand f_inv hfinv_cd, hexpand f hf_cd] at h2_eq
    unfold covHessian3
    simp_rw [hpderiv_eq]
    have hsplit : ∀ (g : Vec3 → ℝ),
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ f p) *
            E a i * E b j) =
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j g) p * E a i * E b j) -
        (∑ i : Fin 3, ∑ j : Fin 3,
          (∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ f p) * E a i * E b j) := by
      intro g; simp only [Fin.sum_univ_three]; ring
    rw [hsplit f_inv, hsplit f, h2_eq]
  -- 3. Differentiate `0 ≡ Z₃ f_inv` along any `v ∈ ℝ³` to evaluate `covHessian3 h f_inv p v (Z₃ p)`
  have hpfinv_d : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv3 j f_inv) p := by
    intro j
    let evj : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
    exact (evj.contDiff.contDiffAt.comp p
      (hfinv_cd.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hchris_symm : ∀ σ i j : Fin 3, christoffel3 h p σ j i = christoffel3 h p σ i j := by
    intro σ i j
    have hp_hsym : ∀ m : Fin 3,
        pderiv3 m (fun y => h y j i) p = pderiv3 m (fun y => h y i j) p := by
      intro m
      have hev : (fun y => h y j i) =ᶠ[𝓝 p] fun y => h y i j := by
        filter_upwards [hh_symm_nhds] with y hy
        have := congr_fun (congr_fun hy i) j
        simpa [Matrix.transpose_apply] using this
      exact pderiv3_eq_of_eventuallyEq hev m
    unfold christoffel3; simp only [hp_hsym, Fin.sum_univ_three]; ring
  have hhess_finv_Z : ∀ v : Vec3,
      covHessian3 h f_inv p v (Z₃ p) =
        (bilinForm3 (h p) v (Z₃ p) / ρ p) * dirDeriv3 f p (gradVec3 h ρ p) := by
    intro v
    have hp_Zfinv : ∀ i : Fin 3,
        pderiv3 i (fun q => dirDeriv3 f_inv q (Z₃ q)) p = 0 := by
      intro i
      rw [pderiv3_eq_of_eventuallyEq hfinv_Z, pderiv3_const]
    have hexp_i : ∀ i : Fin 3,
        pderiv3 i (fun q => dirDeriv3 f_inv q (Z₃ q)) p =
          ∑ j : Fin 3,
            (pderiv3 i (fun q => Z₃ q j) p * pderiv3 j f_inv p +
             Z₃ p j * pderiv3 i (pderiv3 j f_inv) p) := by
      intro i
      unfold dirDeriv3
      rw [pderiv3_sum]
      · exact Finset.sum_congr rfl fun j _ => pderiv3_mul (hZ_cd j) (hpfinv_d j) i
      · intro j _; exact (hZ_cd j).fun_mul (hpfinv_d j)
    have hsum0 : ∑ i : Fin 3, v i * pderiv3 i (fun q => dirDeriv3 f_inv q (Z₃ q)) p = 0 := by
      simp [hp_Zfinv]
    simp_rw [hexp_i] at hsum0
    have halg :
        (∑ i : Fin 3, v i * ∑ j : Fin 3,
          (pderiv3 i (fun q => Z₃ q j) p * pderiv3 j f_inv p +
           Z₃ p j * pderiv3 i (pderiv3 j f_inv) p)) =
        covHessian3 h f_inv p v (Z₃ p) + dirDeriv3 f_inv p (covDerivAlongVec3 h v Z₃ p) := by
      unfold covHessian3 dirDeriv3 covDerivAlongVec3
      simp only [Fin.sum_univ_three, hchris_symm]
      ring
    rw [halg, hcovZ v, hdf_eq_dir] at hsum0
    have hlin : dirDeriv3 f p
        ((dirDeriv3 ρ p v / ρ p) • Z₃ p -
         (bilinForm3 (h p) v (Z₃ p) / ρ p) • gradVec3 h ρ p) =
        (dirDeriv3 ρ p v / ρ p) * dirDeriv3 f p (Z₃ p) -
        (bilinForm3 (h p) v (Z₃ p) / ρ p) * dirDeriv3 f p (gradVec3 h ρ p) := by
      unfold dirDeriv3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hZf0, mul_zero, zero_sub] at hsum0
    linarith only [hsum0]
  -- 4. Compute `(d²/dt²)|_{t=0} f(ψ t)` to link `covHessian3 h f p (Z₃ p) (Z₃ p)` to `covHessian3 h f_inv p (Z₃ p) (Z₃ p)`
  have hZZf_ident :
      deriv (fun t => deriv (fun r => f (ψ r)) t) 0 =
        covHessian3 h f p (Z₃ p) (Z₃ p) + ρ p * dirDeriv3 f p (gradVec3 h ρ p) := by
    have hf_cd1 : ContDiffAt ℝ 1 f p := hf_cd.of_le one_le_two
    have hev_fd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
      filter_upwards [hf_cd1.eventually (by simp)] with q hq
      exact hq.differentiableAt one_ne_zero
    have hpf_d : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv3 j f) p := by
      intro j
      let evj : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
      exact (evj.contDiff.contDiffAt.comp p
        (hf_cd.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hψ_cont : ContinuousAt ψ 0 :=
      continuousAt_pi.mpr fun i => (hψ_hd.self_of_nhds i).continuousAt
    have hnhds_ψ : ψ ⁻¹' {q | DifferentiableAt ℝ f q} ∈ 𝓝 (0 : ℝ) := by
      rw [← hψ0] at hev_fd; exact hψ_cont.preimage_mem_nhds hev_fd
    have hd1_ev : (fun t => deriv (fun r => f (ψ r)) t) =ᶠ[𝓝 0]
        fun t => ∑ j : Fin 3, dψ t j * pderiv3 j f (ψ t) := by
      filter_upwards [hnhds_ψ, hψ_hd] with t htf htψ
      exact (hasDerivAt_comp_vec3 htf htψ).deriv
    have hdψ0 : dψ 0 = Z₃ p := by
      have := hdψ_eq.self_of_nhds; rwa [hψ0] at this
    have haψ_eq : ∀ j : Fin 3, aψ j = ∑ i : Fin 3, Z₃ p i * pderiv3 i (fun q => Z₃ q j) p := by
      intro j
      have hev_j : (fun r => dψ r j) =ᶠ[𝓝 0] fun r => Z₃ (ψ r) j := by
        filter_upwards [hdψ_eq] with r hr; rw [hr]
      have hcomp_j : HasDerivAt (fun r => Z₃ (ψ r) j)
          (dirDeriv3 (fun q => Z₃ q j) p (dψ 0)) 0 := by
        have hZj : DifferentiableAt ℝ (fun q => Z₃ q j) (ψ 0) := by rw [hψ0]; exact hZ_cd j
        have hc := hasDerivAt_comp_vec3 hZj hψ_hd.self_of_nhds
        rwa [hψ0] at hc
      rw [(hdψ_hd j).unique (hcomp_j.congr_of_eventuallyEq hev_j), hdψ0]
      rfl
    have hd2 : HasDerivAt (fun t => ∑ j : Fin 3, dψ t j * pderiv3 j f (ψ t))
        (∑ j : Fin 3,
          (aψ j * pderiv3 j f p + dψ 0 j * dirDeriv3 (pderiv3 j f) p (dψ 0))) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hpj_comp : HasDerivAt (fun t => pderiv3 j f (ψ t))
          (dirDeriv3 (pderiv3 j f) p (dψ 0)) 0 := by
        have hpd : DifferentiableAt ℝ (pderiv3 j f) (ψ 0) := by rw [hψ0]; exact hpf_d j
        have hc := hasDerivAt_comp_vec3 hpd hψ_hd.self_of_nhds
        rwa [hψ0] at hc
      have hm := (hdψ_hd j).fun_mul hpj_comp
      rwa [hψ0] at hm
    rw [(hd2.congr_of_eventuallyEq hd1_ev).deriv, hdψ0]
    simp_rw [haψ_eq]
    have halg :
        (∑ j : Fin 3,
          ((∑ i : Fin 3, Z₃ p i * pderiv3 i (fun q => Z₃ q j) p) * pderiv3 j f p +
           Z₃ p j * dirDeriv3 (pderiv3 j f) p (Z₃ p))) =
        covHessian3 h f p (Z₃ p) (Z₃ p) + dirDeriv3 f p (covDerivAlongVec3 h (Z₃ p) Z₃ p) := by
      unfold covHessian3 dirDeriv3 covDerivAlongVec3
      simp only [Fin.sum_univ_three]; ring
    rw [halg, hcovZ (Z₃ p)]
    have hZf_term : dirDeriv3 f p
        ((dirDeriv3 ρ p (Z₃ p) / ρ p) • Z₃ p -
         (bilinForm3 (h p) (Z₃ p) (Z₃ p) / ρ p) • gradVec3 h ρ p) =
        ρ p * dirDeriv3 f p (gradVec3 h ρ p) := by
      have hbil_ZZ : bilinForm3 (h p) (Z₃ p) (Z₃ p) = -(ρ p) ^ 2 := hZ_norm
      rw [hbil_ZZ]
      have hdiv : -(ρ p) ^ 2 / ρ p = -ρ p := by field_simp [hρ_ne]
      rw [hdiv]
      have h0 := hZf0
      unfold dirDeriv3 at h0
      have hrw :
          dirDeriv3 f p (((dirDeriv3 ρ p (Z₃ p) / ρ p) • Z₃ p) - (-ρ p) • gradVec3 h ρ p) =
            (dirDeriv3 ρ p (Z₃ p) / ρ p) * (∑ i : Fin 3, Z₃ p i * pderiv3 i f p) +
            ρ p * dirDeriv3 f p (gradVec3 h ρ p) := by
        unfold dirDeriv3
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hrw, h0, mul_zero, zero_add]
    rw [hZf_term]
  have hhess_ZZ_eq :
      covHessian3 h f_inv p (Z₃ p) (Z₃ p) =
        covHessian3 h f p (Z₃ p) (Z₃ p) -
          deriv (fun t => deriv (fun r => f (ψ r)) t) 0 := by
    have h1 := hhess_finv_Z (Z₃ p)
    have hbil_ZZ : bilinForm3 (h p) (Z₃ p) (Z₃ p) = -(ρ p) ^ 2 := hZ_norm
    rw [hbil_ZZ] at h1
    have hdiv : -(ρ p) ^ 2 / ρ p = -ρ p := by field_simp [hρ_ne]
    rw [hdiv] at h1
    linarith only [h1, hZZf_ident]
  -- 5. Evaluate `covHessian3 h f_inv p U U < 0` on any nonzero `h p`-null `U ∈ ker(df_inv p)`
  intro U hU_ne hU_tan hU_null
  have hhess_symm : ∀ (g : Vec3 → ℝ), ContDiffAt ℝ 2 g p → ∀ u v : Vec3,
      covHessian3 h g p u v = covHessian3 h g p v u := by
    intro g hg u v
    have hpc : ∀ i j : Fin 3, pderiv3 i (pderiv3 j g) p = pderiv3 j (pderiv3 i g) p :=
      fun i j => pderiv3_comm i j hg
    unfold covHessian3
    simp only [Fin.sum_univ_three, hpc, hchris_symm]; ring
  have hhess_quad_add : ∀ (g : Vec3 → ℝ), ContDiffAt ℝ 2 g p → ∀ (c : ℝ) (u v : Vec3),
      covHessian3 h g p (c • u + v) (c • u + v) =
        c ^ 2 * covHessian3 h g p u u +
        2 * c * covHessian3 h g p v u +
        covHessian3 h g p v v := by
    intro g hg c u v
    have hsym := hhess_symm g hg u v
    unfold covHessian3 at hsym ⊢
    have halg :
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ g p) *
            (c • u + v) i * (c • u + v) j) =
        c ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ g p) *
            u i * u j) +
        c * ((∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ g p) *
            u i * v j) +
         (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ g p) *
            v i * u j)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (pderiv3 j g) p - ∑ σ : Fin 3, christoffel3 h p σ i j * pderiv3 σ g p) *
            v i * v j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [halg, hsym]; ring
  let c_Z : ℝ := -(bilinForm3 (h p) (Z₃ p) U / (ρ p) ^ 2)
  let c₀ : ℝ := bilinForm3 (h p) (E 0) U
  let c₁ : ℝ := bilinForm3 (h p) (E 1) U
  let w : Vec3 := c₀ • E 0 + c₁ • E 1
  have hU_decomp : U = c_Z • Z₃ p + w := by
    have := hbasis_span U
    dsimp [c_Z, c₀, c₁, w]
    rw [← add_assoc]; exact this
  have hw_orthZ : bilinForm3 (h p) w (Z₃ p) = 0 := by
    rw [hhp_sym w (Z₃ p)]
    dsimp [w]
    have hlin : bilinForm3 (h p) (Z₃ p) (c₀ • E 0 + c₁ • E 1) =
        c₀ * bilinForm3 (h p) (Z₃ p) (E 0) + c₁ * bilinForm3 (h p) (Z₃ p) (E 1) := by
      unfold bilinForm3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; ring
    rw [hlin, hE_orthZ 0, hE_orthZ 1]; ring
  have hw_quad : quadForm3 (h p) w = c₀ ^ 2 + c₁ ^ 2 := by
    dsimp [w]; unfold quadForm3
    have hlin : bilinForm3 (h p) (c₀ • E 0 + c₁ • E 1) (c₀ • E 0 + c₁ • E 1) =
        c₀ ^ 2 * bilinForm3 (h p) (E 0) (E 0) +
        c₀ * c₁ * (bilinForm3 (h p) (E 0) (E 1) + bilinForm3 (h p) (E 1) (E 0)) +
        c₁ ^ 2 * bilinForm3 (h p) (E 1) (E 1) := by
      unfold bilinForm3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; ring
    rw [hlin, hE_gram 0 0, hE_gram 0 1, hE_gram 1 0, hE_gram 1 1]; simp
  have hU_quad_eq : quadForm3 (h p) U = -(c_Z ^ 2 * (ρ p) ^ 2) + (c₀ ^ 2 + c₁ ^ 2) := by
    have hlin : quadForm3 (h p) (c_Z • Z₃ p + w) =
        c_Z ^ 2 * quadForm3 (h p) (Z₃ p) +
        c_Z * (bilinForm3 (h p) (Z₃ p) w + bilinForm3 (h p) w (Z₃ p)) +
        quadForm3 (h p) w := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    conv_lhs => rw [hU_decomp]
    rw [hlin, hZ_norm, hhp_sym (Z₃ p) w, hw_orthZ, hw_quad]; ring
  have hcZ_ne : c_Z ≠ 0 := by
    intro hcZ0
    have h0 := hU_null
    rw [hU_quad_eq, hcZ0, zero_pow two_ne_zero, zero_mul, neg_zero, zero_add] at h0
    have hc0_0 : c₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg c₁]) (sq_nonneg c₀))
    have hc1_0 : c₁ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg c₀]) (sq_nonneg c₁))
    apply hU_ne
    rw [hU_decomp, hcZ0, zero_smul, zero_add]
    dsimp [w]; rw [hc0_0, hc1_0, zero_smul, zero_smul, add_zero]
  have hw_hess_eq : covHessian3 h f_inv p w w = covHessian3 h f p w w := by
    have hexp : ∀ (g : Vec3 → ℝ),
        covHessian3 h g p (c₀ • E 0 + c₁ • E 1) (c₀ • E 0 + c₁ • E 1) =
          c₀ ^ 2 * covHessian3 h g p (E 0) (E 0) +
          c₀ * c₁ * (covHessian3 h g p (E 0) (E 1) + covHessian3 h g p (E 1) (E 0)) +
          c₁ ^ 2 * covHessian3 h g p (E 1) (E 1) := by
      intro g; unfold covHessian3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    dsimp [w]
    rw [hexp f_inv, hexp f, hp2_slice 0 0, hp2_slice 0 1, hp2_slice 1 0, hp2_slice 1 1]
  have hwZ_finv : covHessian3 h f_inv p w (Z₃ p) = 0 := by
    rw [hhess_finv_Z w, hw_orthZ, zero_div, zero_mul]
  -- Evaluate `covHessian3 h f p` on `U_plus = c_Z • Z₃ p + w = U` and `U_minus = (-c_Z) • Z₃ p + w`
  let U_minus : Vec3 := (-c_Z) • Z₃ p + w
  have hUm_ne : U_minus ≠ 0 := by
    intro h0
    have hpairZ : bilinForm3 (h p) (Z₃ p) U_minus = c_Z * (ρ p) ^ 2 := by
      dsimp [U_minus]
      have hlin : bilinForm3 (h p) (Z₃ p) ((-c_Z) • Z₃ p + w) =
          (-c_Z) * quadForm3 (h p) (Z₃ p) + bilinForm3 (h p) (Z₃ p) w := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin, hZ_norm, hhp_sym (Z₃ p) w, hw_orthZ]; ring
    rw [h0] at hpairZ
    have hz0 : bilinForm3 (h p) (Z₃ p) 0 = 0 := by unfold bilinForm3; simp
    rw [hz0] at hpairZ
    exact mul_ne_zero hcZ_ne hρ2_ne hpairZ.symm
  have hw_tan_f : dirDeriv3 f p w = 0 := by
    have hUtan_f : dirDeriv3 f p U = 0 := by rwa [← hdf_eq_dir U]
    rw [hU_decomp] at hUtan_f
    have hlin : dirDeriv3 f p (c_Z • Z₃ p + w) = c_Z * dirDeriv3 f p (Z₃ p) + dirDeriv3 f p w := by
      unfold dirDeriv3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hZf0, mul_zero, zero_add] at hUtan_f
    exact hUtan_f
  have hUm_tan : dirDeriv3 f p U_minus = 0 := by
    dsimp [U_minus]
    have hlin : dirDeriv3 f p ((-c_Z) • Z₃ p + w) = (-c_Z) * dirDeriv3 f p (Z₃ p) + dirDeriv3 f p w := by
      unfold dirDeriv3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hZf0, hw_tan_f]; ring
  have hUm_null : quadForm3 (h p) U_minus = 0 := by
    dsimp [U_minus]
    have hlin : quadForm3 (h p) ((-c_Z) • Z₃ p + w) =
        (-c_Z) ^ 2 * quadForm3 (h p) (Z₃ p) +
        (-c_Z) * (bilinForm3 (h p) (Z₃ p) w + bilinForm3 (h p) w (Z₃ p)) +
        quadForm3 (h p) w := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hZ_norm, hhp_sym (Z₃ p) w, hw_orthZ, hw_quad]
    linarith only [hU_null, hU_quad_eq]
  have hU_f_neg : covHessian3 h f p U U < 0 :=
    hf_null_neg U hU_ne (by rwa [← hdf_eq_dir U]) hU_null
  have hUm_f_neg : covHessian3 h f p U_minus U_minus < 0 :=
    hf_null_neg U_minus hUm_ne hUm_tan hUm_null
  have havg_f :
      (covHessian3 h f p U U + covHessian3 h f p U_minus U_minus) / 2 =
        c_Z ^ 2 * covHessian3 h f p (Z₃ p) (Z₃ p) + covHessian3 h f p w w := by
    have h1 := hhess_quad_add f hf_cd c_Z (Z₃ p) w
    rw [← hU_decomp] at h1
    have h2 := hhess_quad_add f hf_cd (-c_Z) (Z₃ p) w
    change covHessian3 h f p U_minus U_minus = _ at h2
    linarith only [h1, h2]
  have hfinv_U :
      covHessian3 h f_inv p U U =
        (covHessian3 h f p U U + covHessian3 h f p U_minus U_minus) / 2 -
        c_Z ^ 2 * deriv (fun t => deriv (fun r => f (ψ r)) t) 0 := by
    have h1 := hhess_quad_add f_inv hfinv_cd c_Z (Z₃ p) w
    rw [← hU_decomp, hwZ_finv, hw_hess_eq, hhess_ZZ_eq] at h1
    linarith only [h1, havg_f]
  have hpen_nn : 0 ≤ c_Z ^ 2 * deriv (fun t => deriv (fun r => f (ψ r)) t) 0 :=
    mul_nonneg (sq_nonneg c_Z) hZZf_nn
  linarith only [hfinv_U, hU_f_neg, hUm_f_neg, hpen_nn]

end TruthMines.DegenerateErgoregionKillingExtension

