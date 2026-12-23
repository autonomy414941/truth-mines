module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionBoundaryReach4

/-!
# One-Sided Boundary Kostant Transport, Optical Flow Slice `(S, q_opt)`, and Geodesic Convexity

Formalizes the first part of Subsection 4.3 (Radu Lemma 4.6 and the invariant null-Hessian
comparison `(4.52)–(4.55)`, `arXiv:2609.23872v3`, pages 40–42) for any maximal rotational extension
triple `(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

* **`3D` Pullback & `2D` Optical Warped Metric Calculus** (`christoffel3_pullbackMetric3_mulVec`,
  `covHessian3_pullbackMetric3_eq`, `exists_short_metric2_geodesic_bvp`,
  `opticalWarpedMetric3_null_pregeodesic`, `covHessian3_opticalWarpedMetric3_graph_eq`, and
  `null_hessian_invariant_modification3`):
  Establishes the diffeomorphism pullback laws for `3D` Christoffel symbols and covariant Hessians,
  the short `2D` geodesic boundary-value problem, the optical-to-`3D` null pre-geodesic lift
  `(4.50)`, the cubic graph second-derivative identity `(3.15)–(3.18)`, and the flow-invariant
  null-Hessian comparison `(4.55)`.
* **One-Sided Boundary Kostant Extension, Flow Slice `(S, q_opt)`, and Short `q_opt`-Geodesic
  Convexity** (`exists_smooth_local_diffeo3`, `exists_kostant_s_transport_extension4`, and
  `one_sided_graph_optical_flow_chart_and_convexity4`, Radu Lemma 4.6):
  Integrates the `20`-component Kostant transport ODE across a local semiconvex boundary graph
  `Σ = {s = v(x)}`, proves `Z̃`-flow invariance of `U_-` and `Σ`, constructs the `Z̃(q₀)^⊥_h`-tangent
  flow chart `(ϕ, y, s)` and smooth `2D` Riemannian optical metric `q_opt` with `dβ = 0` on
  `{s ≤ v_S(y)}`, and establishes short `q_opt`-geodesic convexity of `C = {s ≥ v_S(y)}`.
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
    {σ : Vec2 → Vec3}
    (hσ_cd : ContDiffAt ℝ 2 σ 0)
    (hσ0 : σ 0 = p)
    (hσ_pd : ∀ a : Fin 2, ∀ i : Fin 3, pderiv2 a (fun u => σ u i) 0 = E a i)
    (hfinv_slice : ∀ᶠ u : Vec2 in 𝓝 0, f_inv (σ u) = f (σ u)) :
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
  have hσ_cd1 : ContDiffAt ℝ 1 σ 0 := hσ_cd.of_le one_le_two
  have hσ_d0 : DifferentiableAt ℝ σ 0 := hσ_cd1.differentiableAt one_ne_zero
  have hσ_ca0 : ContinuousAt σ 0 := hσ_d0.continuousAt
  have hσi_cd : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun u => σ u i) 0 := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt).comp
      0 hσ_cd
  have hσi_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun u => σ u i) 0 := fun i =>
    ((hσi_cd i).of_le one_le_two).differentiableAt one_ne_zero
  have hfd_σ0 : ∀ a : Fin 2, fderiv ℝ σ 0 (basisVec2 a) = E a := by
    intro a; ext i
    have hcomp : HasFDerivAt (fun u => σ u i)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).comp (fderiv ℝ σ 0)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp
        0 hσ_d0.hasFDerivAt
    have hp : pderiv2 a (fun u => σ u i) 0 = (fderiv ℝ σ 0 (basisVec2 a)) i := by
      unfold pderiv2; rw [hcomp.fderiv]; rfl
    rw [← hp, hσ_pd a i]
  have hdir_E : ∀ a : Fin 2, dirDeriv3 f_inv p (E a) = dirDeriv3 f p (E a) := by
    intro a
    have hline_ev : (fun τ : ℝ => f_inv (σ (τ • basisVec2 a))) =ᶠ[𝓝 0]
        fun τ : ℝ => f (σ (τ • basisVec2 a)) := by
      have hc : ContinuousAt (fun τ : ℝ => τ • basisVec2 a) 0 := by
        refine continuousAt_pi.mpr fun b => ?_
        have hfn : (fun τ : ℝ => (τ • basisVec2 a) b) = fun τ : ℝ => τ * basisVec2 a b := rfl
        rw [hfn]
        exact (continuous_id.mul continuous_const).continuousAt
      have h0 : (0 : ℝ) • basisVec2 a = 0 := zero_smul ℝ _
      rw [← h0] at hfinv_slice
      exact hc.eventually hfinv_slice
    have hlin_hd : HasDerivAt (fun τ : ℝ => τ • basisVec2 a) (basisVec2 a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 a)
    have hcurve : ∀ i : Fin 3,
        HasDerivAt (fun τ : ℝ => σ (τ • basisVec2 a) i) (E a i) 0 := by
      intro i
      have h0_sm : (0 : ℝ) • basisVec2 a = 0 := zero_smul ℝ _
      have hd_i : HasFDerivAt (fun u => σ u i) (fderiv ℝ (fun u => σ u i) 0)
          ((0 : ℝ) • basisVec2 a) := by
        rw [h0_sm]; exact (hσi_d0 i).hasFDerivAt
      have hc := hd_i.comp_hasDerivAt 0 hlin_hd
      have hval : fderiv ℝ (fun u => σ u i) 0 (basisVec2 a) = E a i := hσ_pd a i
      rwa [hval] at hc
    have h0_eq : σ ((0 : ℝ) • basisVec2 a) = p := by rw [zero_smul]; exact hσ0
    have hd1 : HasDerivAt (fun τ : ℝ => f_inv (σ (τ • basisVec2 a)))
        (dirDeriv3 f_inv p (E a)) 0 := by
      rw [← h0_eq] at hfinv_d
      have h := hasDerivAt_comp_vec3 hfinv_d hcurve
      rwa [h0_eq] at h
    have hd2 : HasDerivAt (fun τ : ℝ => f (σ (τ • basisVec2 a)))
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
    have h2_eq : pderiv2 a (pderiv2 b (f_inv ∘ σ)) 0 =
        pderiv2 a (pderiv2 b (f ∘ σ)) 0 := by
      have hp1_ev : pderiv2 b (f_inv ∘ σ) =ᶠ[𝓝 0] pderiv2 b (f ∘ σ) := by
        filter_upwards [eventually_eventually_nhds.mpr hfinv_slice] with u hu
        have hu' : f_inv ∘ σ =ᶠ[𝓝 u] f ∘ σ := hu
        unfold pderiv2; rw [hu'.fderiv_eq]
      change fderiv ℝ (pderiv2 b (f_inv ∘ σ)) 0 (basisVec2 a) =
        fderiv ℝ (pderiv2 b (f ∘ σ)) 0 (basisVec2 a)
      rw [hp1_ev.fderiv_eq]
    have hexpand : ∀ (g : Vec3 → ℝ), ContDiffAt ℝ 2 g p →
        pderiv2 a (pderiv2 b (g ∘ σ)) 0 =
          (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j g) p * E a i * E b j) +
          (∑ j : Fin 3, pderiv3 j g p * pderiv2 a (pderiv2 b (fun u => σ u j)) 0) := by
      intro g hg
      have hg_cd1 : ContDiffAt ℝ 1 g p := hg.of_le one_le_two
      have hev_gd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q := by
        filter_upwards [hg_cd1.eventually (by simp)] with q hq
        exact hq.differentiableAt one_ne_zero
      have hev_σd : ∀ᶠ u in 𝓝 (0 : Vec2), DifferentiableAt ℝ σ u := by
        filter_upwards [hσ_cd1.eventually (by simp)] with u hu
        exact hu.differentiableAt one_ne_zero
      have hpg_d : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv3 j g) p := by
        intro j
        let evj : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
        exact (evj.contDiff.contDiffAt.comp p
          (hg.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hpσ_d : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv2 b (fun u => σ u j)) 0 := by
        intro j
        let evb : (Vec2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec2 b)
        exact (evb.contDiff.contDiffAt.comp 0
          ((hσi_cd j).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hp1_g : pderiv2 b (g ∘ σ) =ᶠ[𝓝 0]
          fun u => ∑ j : Fin 3, pderiv2 b (fun w => σ w j) u * pderiv3 j g (σ u) := by
        have hnhds : σ ⁻¹' {q | DifferentiableAt ℝ g q} ∈ 𝓝 0 := by
          rw [← hσ0] at hev_gd
          exact hσ_ca0.preimage_mem_nhds hev_gd
        filter_upwards [hnhds, hev_σd] with u hug huσ
        unfold pderiv2
        have hcomp : HasFDerivAt (g ∘ σ) ((fderiv ℝ g (σ u)).comp (fderiv ℝ σ u)) u :=
          hug.hasFDerivAt.comp u huσ.hasFDerivAt
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv3 g (σ u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcj : HasFDerivAt (fun w => σ w j)
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)).comp (fderiv ℝ σ u)) u :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).comp
            u huσ.hasFDerivAt
        rw [hcj.fderiv]; rfl
      change fderiv ℝ (pderiv2 b (g ∘ σ)) 0 (basisVec2 a) = _
      rw [hp1_g.fderiv_eq]
      have hsum_fd : HasFDerivAt
          (fun u : Vec2 => ∑ j : Fin 3, pderiv2 b (fun w => σ w j) u * pderiv3 j g (σ u))
          (∑ j : Fin 3,
            ((pderiv3 j g p) • fderiv ℝ (pderiv2 b (fun w => σ w j)) 0 +
             (E b j) • ((fderiv ℝ (pderiv3 j g) p).comp (fderiv ℝ σ 0)))) 0 := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have h1 : HasFDerivAt (pderiv2 b (fun w => σ w j))
            (fderiv ℝ (pderiv2 b (fun w => σ w j)) 0) 0 := (hpσ_d j).hasFDerivAt
        have h2 : HasFDerivAt (fun u => pderiv3 j g (σ u))
            ((fderiv ℝ (pderiv3 j g) p).comp (fderiv ℝ σ 0)) 0 := by
          have hd0 : HasFDerivAt (pderiv3 j g) (fderiv ℝ (pderiv3 j g) p) (σ 0) := by
            rw [hσ0]; exact (hpg_d j).hasFDerivAt
          exact hd0.comp (0 : Vec2) hσ_d0.hasFDerivAt
        have hm := h1.fun_mul h2
        rw [hσ0, hσ_pd b j, add_comm] at hm
        exact hm
      rw [hsum_fd.fderiv]
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, hfd_σ0 a, smul_eq_mul, fderiv_apply_eq_sum_pderiv3 _ p]
      change (∑ j : Fin 3,
          (pderiv3 j g p * pderiv2 a (pderiv2 b (fun w => σ w j)) 0 +
           E b j * ∑ i : Fin 3, E a i * pderiv3 i (pderiv3 j g) p)) = _
      simp only [Fin.sum_univ_three]; ring
    rw [hexpand f_inv hfinv_cd, hexpand f hf_cd] at h2_eq
    simp_rw [hpderiv_eq] at h2_eq
    have h2_eq' :
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f_inv) p * E a i * E b j) =
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f) p * E a i * E b j) := by
      linarith only [h2_eq]
    clear h2_eq
    have h2_eq := h2_eq'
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

/-! ### 1B. Smooth `3D` local inverse function theorem, one-sided Kostant transport, and Lemma 4.6 -/

/-- Smooth (`C^∞`) `3D` Inverse Function Theorem wrapper: if `Ψ : ℝ³ → ℝ³` is `C^∞` on an open
domain `U ∋ z₀` and `IsUnit (jacMatrix3 Ψ z₀).det`, then `Ψ` restricts to a `C^∞` diffeomorphism
between open neighborhoods `V_z ⊆ U` of `z₀` and `V_q` of `Ψ z₀` with non-singular Jacobian
everywhere on `V_z`. -/
lemma exists_smooth_local_diffeo3
    {U : Set Vec3} (hU : IsOpen U) {Ψ : Vec3 → Vec3}
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U)
    {z₀ : Vec3} (hz₀ : z₀ ∈ U) (hdet₀ : IsUnit (jacMatrix3 Ψ z₀).det) :
    ∃ (V_z V_q : Set Vec3) (Ψ_inv : Vec3 → Vec3),
      IsOpen V_z ∧ z₀ ∈ V_z ∧ V_z ⊆ U ∧
      IsOpen V_q ∧ Ψ z₀ ∈ V_q ∧
      MapsTo Ψ V_z V_q ∧ MapsTo Ψ_inv V_q V_z ∧
      (∀ z ∈ V_z, Ψ_inv (Ψ z) = z) ∧
      (∀ q ∈ V_q, Ψ (Ψ_inv q) = q) ∧
      (∀ z ∈ V_z, IsUnit (jacMatrix3 Ψ z).det) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_inv q i) V_q) := by
  have hΨ_cd_pi : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U := contDiffOn_pi.mpr hΨ_cd
  have hdet_cont : ContinuousOn (fun z => (jacMatrix3 Ψ z).det) U := by
    have hfn : (fun z => (jacMatrix3 Ψ z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3, jacMatrix3 Ψ z (σ i) i := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hfn]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ =>
        (contDiffOn_jacMatrix3 hU hΨ_cd (σ i) i).continuousOn)
  let U_det : Set Vec3 := {z ∈ U | (jacMatrix3 Ψ z).det ≠ 0}
  have hU_det_open : IsOpen U_det :=
    hdet_cont.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℝ)))
  have hz₀_Udet : z₀ ∈ U_det := ⟨hz₀, isUnit_iff_ne_zero.mp hdet₀⟩
  have hfderiv_equiv : ∀ z ∈ U_det, ∃ L_eq : Vec3 ≃L[ℝ] Vec3,
      HasFDerivAt Ψ (L_eq : Vec3 →L[ℝ] Vec3) z := by
    intro z hz
    have huJ : IsUnit (jacMatrix3 Ψ z).det := isUnit_iff_ne_zero.mpr hz.2
    have hΨ_dz : DifferentiableAt ℝ Ψ z :=
      ((hΨ_cd_pi.contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)).differentiableAt one_ne_zero
    have hfd_eq_mul : ∀ v : Vec3, fderiv ℝ Ψ z v = (jacMatrix3 Ψ z).mulVec v := by
      intro v; ext i
      have hci : HasFDerivAt (fun w => Ψ w i)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).comp
            (fderiv ℝ Ψ z)) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp
          z hΨ_dz.hasFDerivAt
      have hp : ∀ a : Fin 3, jacMatrix3 Ψ z i a = (fderiv ℝ Ψ z (basisVec3 a)) i := by
        intro a; unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]; rw [hci.fderiv]; rfl
      conv_lhs => rw [vec3_eq_sum_basisVec3 v]
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← hp, mul_comm]
    let e_lin : Vec3 ≃ₗ[ℝ] Vec3 :=
      LinearEquiv.ofLinearMap
        (Matrix.toLin' (jacMatrix3 Ψ z))
        (Matrix.toLin' (jacMatrix3 Ψ z)⁻¹)
        (LinearMap.ext fun v => by
          change (jacMatrix3 Ψ z).mulVec ((jacMatrix3 Ψ z)⁻¹.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huJ, Matrix.one_mulVec])
        (LinearMap.ext fun v => by
          change (jacMatrix3 Ψ z)⁻¹.mulVec ((jacMatrix3 Ψ z).mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huJ, Matrix.one_mulVec])
    let L_eq : Vec3 ≃L[ℝ] Vec3 := e_lin.toContinuousLinearEquiv
    refine ⟨L_eq, ?_⟩
    have hclm : (L_eq : Vec3 →L[ℝ] Vec3) = fderiv ℝ Ψ z := by
      ext v i
      rw [hfd_eq_mul v]
      rfl
    rw [hclm]
    exact hΨ_dz.hasFDerivAt
  obtain ⟨L₀, hΨ_hd₀⟩ := hfderiv_equiv z₀ hz₀_Udet
  have hΨ_at₀ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z₀ := hΨ_cd_pi.contDiffAt (hU.mem_nhds hz₀)
  let e := hΨ_at₀.toOpenPartialHomeomorph Ψ hΨ_hd₀ (by simp)
  have he_coe : (e : Vec3 → Vec3) = Ψ :=
    hΨ_at₀.toOpenPartialHomeomorph_coe hΨ_hd₀ (by simp)
  have hz₀_src : z₀ ∈ e.source :=
    hΨ_at₀.mem_toOpenPartialHomeomorph_source hΨ_hd₀ (by simp)
  have hq₀_tgt : Ψ z₀ ∈ e.target :=
    hΨ_at₀.image_mem_toOpenPartialHomeomorph_target hΨ_hd₀ (by simp)
  let V_q : Set Vec3 := e.target ∩ e.symm ⁻¹' (e.source ∩ U_det)
  have hVq_open : IsOpen V_q :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hU_det_open)
  have hq₀_Vq : Ψ z₀ ∈ V_q := by
    refine ⟨hq₀_tgt, ?_⟩
    change e.symm (Ψ z₀) ∈ e.source ∩ U_det
    have hsym0 : e.symm (Ψ z₀) = z₀ := by
      rw [← he_coe]; exact e.left_inv hz₀_src
    rw [hsym0]; exact ⟨hz₀_src, hz₀_Udet⟩
  let V_z : Set Vec3 := (e.source ∩ U_det) ∩ e ⁻¹' V_q
  have hVz_open : IsOpen V_z :=
    (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (e.open_source.inter hU_det_open) hVq_open
  have hz₀_Vz : z₀ ∈ V_z := by
    refine ⟨⟨hz₀_src, hz₀_Udet⟩, ?_⟩
    change e z₀ ∈ V_q; rw [he_coe]; exact hq₀_Vq
  have hVz_sub_U : V_z ⊆ U := fun _ hz => hz.1.2.1
  have hmaps_Ψ : MapsTo Ψ V_z V_q := by
    intro z hz; rw [← he_coe]; exact hz.2
  have hmaps_inv : MapsTo e.symm V_q V_z := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    change e (e.symm q) ∈ V_q
    rw [e.right_inv hq.1]; exact hq
  have hleft : ∀ z ∈ V_z, e.symm (Ψ z) = z := by
    intro z hz; rw [← he_coe]; exact e.left_inv hz.1.1
  have hright : ∀ q ∈ V_q, Ψ (e.symm q) = q := by
    intro q hq; rw [← he_coe]; exact e.right_inv hq.1
  have hdet_Vz : ∀ z ∈ V_z, IsUnit (jacMatrix3 Ψ z).det :=
    fun z hz => isUnit_iff_ne_zero.mpr hz.1.2.2
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) e.symm V_q := by
    intro q hq
    let z := e.symm q
    have hz_Vz : z ∈ V_z := hmaps_inv hq
    obtain ⟨L_z, hΨ_hdz⟩ := hfderiv_equiv z hz_Vz.1.2
    have hΨ_atz : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z := hΨ_cd_pi.contDiffAt (hU.mem_nhds hz_Vz.1.2.1)
    let e_z := hΨ_atz.toOpenPartialHomeomorph Ψ hΨ_hdz (by simp)
    have hez_coe : (e_z : Vec3 → Vec3) = Ψ :=
      hΨ_atz.toOpenPartialHomeomorph_coe hΨ_hdz (by simp)
    have hz_ez_src : z ∈ e_z.source :=
      hΨ_atz.mem_toOpenPartialHomeomorph_source hΨ_hdz (by simp)
    have hΨz_eq : Ψ z = q := hright q hq
    have hq_ez_tgt : q ∈ e_z.target := by
      rw [← hΨz_eq]
      exact hΨ_atz.image_mem_toOpenPartialHomeomorph_target hΨ_hdz (by simp)
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) e_z.symm q := by
      rw [← hΨz_eq]
      exact hΨ_atz.to_localInverse hΨ_hdz (by simp)
    have hnhds : V_q ∩ (e_z.target ∩ e_z.symm ⁻¹' V_z) ∈ 𝓝 q := by
      have hopen_ez : IsOpen (e_z.target ∩ e_z.symm ⁻¹' V_z) :=
        e_z.continuousOn_symm.isOpen_inter_preimage e_z.open_target hVz_open
      have hmem_ez : q ∈ e_z.target ∩ e_z.symm ⁻¹' V_z := by
        refine ⟨hq_ez_tgt, ?_⟩
        change e_z.symm q ∈ V_z
        have heq_z : e_z.symm q = z := by
          rw [← hΨz_eq, ← hez_coe]; exact e_z.left_inv hz_ez_src
        rw [heq_z]; exact hz_Vz
      exact (hVq_open.inter hopen_ez).mem_nhds ⟨hq, hmem_ez⟩
    have hev : e.symm =ᶠ[𝓝 q] e_z.symm := by
      filter_upwards [hnhds] with y ⟨hy_Vq, hy_ez_tgt, hy_ez_Vz⟩
      have h1 : e (e.symm y) = y := e.right_inv hy_Vq.1
      have h2 : e (e_z.symm y) = y := by
        rw [he_coe, ← hez_coe]; exact e_z.right_inv hy_ez_tgt
      exact e.injOn (hmaps_inv hy_Vq).1.1 hy_ez_Vz.1.1 (h1.trans h2.symm)
    exact (hloc_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨V_z, V_q, e.symm, hVz_open, hz₀_Vz, hVz_sub_U, hVq_open, hq₀_Vq,
    hmaps_Ψ, hmaps_inv, hleft, hright, hdet_Vz, fun i => ?_⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn
    hinv_cd

/-- Local affine box `φ_L(x, s) = q₀ + L (x, s)` (`(x, s) ∈ B₂(0, ρ_x) × (-δ_s, δ_s)`) in which
`Σ = {s = v(x)} ⊆ frontier H` is a Lipschitz semiconvex boundary graph with exterior side
`U_- = {s < v(x)} ⊆ extDomain3 S P H`. -/
structure IsOneSidedSemiconvexGraphBox4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    (H : Set Vec3) (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ) : Prop where
  det_unit : IsUnit L.det
  ρ_pos : 0 < ρ_x
  δ_pos : 0 < δ_s
  C'_nonneg : 0 ≤ C'
  K_pos : 0 < K_lip
  box_in_erg : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
    q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus
  v_zero : v 0 = 0
  v_abs_le : ∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2
  v_lip : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
    |v y - v x| ≤ K_lip * euclidNorm2 (y - x)
  v_semiconvex : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x)
  under_in_ext : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
    s < v x → q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H
  graph_in_frontier : ∀ x ∈ euclidBall2 0 ρ_x,
    q₀ + L.mulVec (splitVec3 x (v x)) ∈ frontier H

/-- Pack a `20`-component `KillJet4` together with `(x : Vec2, s : ℝ)` into `Fin 23 → ℝ`. -/
private def pack23 (x : Vec2) (s : ℝ) (J : KillJet4) : Fin 23 → ℝ :=
  fun k =>
    if k.1 = 0 then x 0
    else if k.1 = 1 then x 1
    else if k.1 = 2 then s
    else if h4 : k.1 < 7 then J.1 ⟨k.1 - 3, by omega⟩
    else J.2 ⟨(k.1 - 7) / 4, by omega⟩ ⟨(k.1 - 7) % 4, by omega⟩

private def unpackX23 (z : Fin 23 → ℝ) : Vec2 := ![z 0, z 1]

private def unpackS23 (z : Fin 23 → ℝ) : ℝ := z 2

private def unpackJet23 (z : Fin 23 → ℝ) : KillJet4 :=
  (fun b : Fin 4 => z ⟨b.1 + 3, by omega⟩,
   fun a b : Fin 4 => z ⟨7 + 4 * a.1 + b.1, by omega⟩)

private lemma unpack_pack23 (x : Vec2) (s : ℝ) (J : KillJet4) :
    unpackX23 (pack23 x s J) = x ∧
    unpackS23 (pack23 x s J) = s ∧
    unpackJet23 (pack23 x s J) = J := by
  refine ⟨?_, rfl, ?_⟩
  · ext a; fin_cases a <;> rfl
  · refine Prod.ext ?_ ?_
    · ext b; fin_cases b <;> rfl
    · ext a b; fin_cases a <;> fin_cases b <;> rfl

set_option maxHeartbeats 800000 in
/-- Integrate the `20`-component linear Kostant transport ODE `(4.45)` in `s` from `{s = s_-} ⊆ U_-`
across a one-sided semiconvex boundary graph `Σ = {s = v(x)}`, producing a `C^∞` jet field
`J_tilde : Vec2 → ℝ → KillJet4` on a shrunk box `B₂(0, ρ₁) × (-δ₁, δ₁)` (`|v x| ≤ δ₁ / 3`) that
agrees with `killingJetSlice3 S Z (φ_L(x, s))` on `{s < v(x)}`. -/
lemma exists_kostant_s_transport_extension4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v) :
    ∃ (ρ₁ δ₁ : ℝ) (J_tilde : Vec2 → ℝ → KillJet4),
      0 < ρ₁ ∧ ρ₁ < ρ_x ∧ 0 < δ₁ ∧ δ₁ < δ_s ∧
      (∀ x ∈ euclidBall2 0 ρ₁, |v x| ≤ δ₁ / 3) ∧
      (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (J_tilde p.1 p.2).1 b)
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁)) ∧
      (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (J_tilde p.1 p.2).2 a b)
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁)) ∧
      (∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Ioo (-δ₁) δ₁,
        (∀ b : Fin 4,
          HasDerivAt (fun r => (J_tilde x r).1 b)
            ((kostantTransportOp4 S.g
              (spacetimePoint4 0 (q₀ + L.mulVec (splitVec3 x s)))
              (spacetimePoint4 0 (L.mulVec ![0, 0, 1]))
              (J_tilde x s)).1 b) s) ∧
        (∀ a b : Fin 4,
          HasDerivAt (fun r => (J_tilde x r).2 a b)
            ((kostantTransportOp4 S.g
              (spacetimePoint4 0 (q₀ + L.mulVec (splitVec3 x s)))
              (spacetimePoint4 0 (L.mulVec ![0, 0, 1]))
              (J_tilde x s)).2 a b) s)) ∧
      (∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Ioo (-δ₁) (v x),
        J_tilde x s = killingJetSlice3 S Z (q₀ + L.mulVec (splitVec3 x s))) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hgΩ.lorentzian y hy).det_neg
  let φ_L : Vec2 → ℝ → Vec3 := fun x s => q₀ + L.mulVec (splitVec3 x s)
  let v_dir : Vec4 := spacetimePoint4 0 (L.mulVec ![0, 0, 1])
  let δ₁ : ℝ := δ_s / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hbox.δ_pos
  have hδ₁_lt : δ₁ < δ_s := half_lt_self hbox.δ_pos
  let ρ₁ : ℝ := min (ρ_x / 3) (δ₁ / (6 * (K_lip + 1)))
  have hK1_pos : 0 < 6 * (K_lip + 1) := by linarith [hbox.K_pos]
  have hρ₁_pos : 0 < ρ₁ := lt_min (by linarith [hbox.ρ_pos]) (div_pos hδ₁_pos hK1_pos)
  have h2ρ₁_lt : 2 * ρ₁ < ρ_x := by
    have hle : ρ₁ ≤ ρ_x / 3 := min_le_left _ _
    linarith [hbox.ρ_pos]
  have hρ₁_lt : ρ₁ < ρ_x := by linarith [hρ₁_pos, h2ρ₁_lt]
  have h2ρ₁_pos : 0 < 2 * ρ₁ := by linarith [hρ₁_pos]
  have hv_le_2ρ₁ : ∀ x ∈ euclidBall2 0 (2 * ρ₁), |v x| ≤ δ₁ / 3 := by
    intro x hx
    have hx_ρ : x ∈ euclidBall2 0 ρ_x := by
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
      linarith
    have h0_mem : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
      ⟨hbox.ρ_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hbox.ρ_pos⟩
    have hlip := hbox.v_lip 0 h0_mem x hx_ρ
    rw [hbox.v_zero, sub_zero, sub_zero] at hlip
    have hnx : euclidNorm2 x < 2 * ρ₁ := by
      have := (mem_euclidBall2_iff_norm h2ρ₁_pos).mp hx
      simpa [sub_zero] using this
    have hle2 : ρ₁ ≤ δ₁ / (6 * (K_lip + 1)) := min_le_right _ _
    have hKp1_pos : 0 < K_lip + 1 := by linarith [hbox.K_pos]
    have h1 : K_lip * (2 * ρ₁) ≤ (K_lip + 1) * (2 * (δ₁ / (6 * (K_lip + 1)))) := by
      nlinarith [hbox.K_pos, hρ₁_pos, hle2]
    have h2 : (K_lip + 1) * (2 * (δ₁ / (6 * (K_lip + 1)))) = δ₁ / 3 := by
      field_simp [ne_of_gt hKp1_pos]; ring
    calc |v x| ≤ K_lip * euclidNorm2 x := hlip
      _ ≤ K_lip * (2 * ρ₁) := mul_le_mul_of_nonneg_left (le_of_lt hnx) (le_of_lt hbox.K_pos)
      _ ≤ δ₁ / 3 := by linarith
  let s_min : ℝ := -(2 * δ₁ / 3)
  have hs_min_Ioo : s_min ∈ Ioo (-δ₁) (-δ₁ / 2) := by
    dsimp [s_min]; constructor <;> linarith
  have hs_min_lt_v : ∀ x ∈ euclidBall2 0 (2 * ρ₁), s_min < v x := by
    intro x hx
    have habs := (abs_le.mp (hv_le_2ρ₁ x hx)).1
    dsimp [s_min]; linarith
  let U_23 : Set (Fin 23 → ℝ) :=
    {z | unpackX23 z ∈ euclidBall2 0 ρ_x ∧ unpackS23 z ∈ Ioo (-δ_s) δ_s}
  have hcont_X23 : Continuous unpackX23 :=
    continuous_pi fun a => by fin_cases a <;> exact continuous_apply _
  have hcont_S23 : Continuous unpackS23 := continuous_apply 2
  have hU23_open : IsOpen U_23 :=
    ((isOpen_euclidBall2 0 ρ_x).preimage hcont_X23).inter (isOpen_Ioo.preimage hcont_S23)
  let pt4_23 : (Fin 23 → ℝ) → Vec4 :=
    fun z => spacetimePoint4 0 (φ_L (unpackX23 z) (unpackS23 z))
  have hpt4_23_cd : ContDiff ℝ (⊤ : ℕ∞) pt4_23 := by
    have hsplit_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Fin 23 → ℝ => splitVec3 (unpackX23 z) (unpackS23 z)) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 0).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 1).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 2).contDiff
    have hL_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => q₀ + L.mulVec w) := by
      refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
      have hfn : (fun w : Vec3 => (L.mulVec w) i) =
          fun w : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j w := by
        ext w; simp [Matrix.mulVec, dotProduct, coordCLM3]
      rw [hfn]
      exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
    exact contDiff_spacetimePoint4.comp (contDiff_const.prodMk (hL_cd.comp hsplit_cd))
  have hmaps_23_Ω : MapsTo pt4_23 U_23 (stationaryCylinder4 S.Ω₃) := by
    intro z ⟨hx, hs⟩
    exact (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
      (S.Q_sub_Ω₃ (hbox.box_in_erg (unpackX23 z) hx (unpackS23 z) hs).1.1)
  let F_23 : (Fin 23 → ℝ) → (Fin 23 → ℝ) :=
    fun z => pack23 0 1 (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z))
  have hF23_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_23 U_23 := by
    have hchr : ∀ τ u b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 S.g (pt4_23 z) τ u b) U_23 :=
      fun τ u b =>
        (contDiffOn_christoffel4 hUΩ_open hgΩ.smooth hdet_ne_Ω τ u b).comp
          hpt4_23_cd.contDiffOn hmaps_23_Ω
    have hriem : ∀ b a u s : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemannLow4 S.g (pt4_23 z) b a u s) U_23 :=
      fun b a u s =>
        ContDiffOn.sum fun k _ =>
          ((hgΩ.smooth b k).comp hpt4_23_cd.contDiffOn hmaps_23_Ω).mul
            ((contDiffOn_riemann4 hUΩ_open hgΩ.smooth hdet_ne_Ω k a u s).comp
              hpt4_23_cd.contDiffOn hmaps_23_Ω)
    have hinv : ∀ s p : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (S.g (pt4_23 z))⁻¹ s p) U_23 := by
      intro s p z hz
      have hy : pt4_23 z ∈ stationaryCylinder4 S.Ω₃ := hmaps_23_Ω hz
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ s p) (pt4_23 z) :=
        contDiffAt_matrix_inv_entry4
          (fun i j => (hgΩ.smooth i j).contDiffAt (hUΩ_open.mem_nhds hy))
          (hdet_ne_Ω _ hy) s p
      exact (h1.comp z hpt4_23_cd.contDiffAt).contDiffWithinAt
    have hJ1 : ∀ b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 23 → ℝ => (unpackJet23 z).1 b) U_23 :=
      fun b => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
        ⟨b.1 + 3, by omega⟩).contDiff).contDiffOn
    have hJ2 : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 23 → ℝ => (unpackJet23 z).2 a b) U_23 :=
      fun a b => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
        ⟨7 + 4 * a.1 + b.1, by omega⟩).contDiff).contDiffOn
    have hkop1 : ∀ b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z)).1 b) U_23 := by
      intro b; unfold kostantTransportOp4; dsimp only
      exact ContDiffOn.sum fun u _ =>
        (contDiffOn_const (c := v_dir u)).mul
          ((hJ2 u b).add (ContDiffOn.sum fun τ _ => (hchr τ u b).mul (hJ1 τ)))
    have hkop2 : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z)).2 a b) U_23 := by
      intro a b; unfold kostantTransportOp4; dsimp only
      exact ContDiffOn.sum fun u _ =>
        (contDiffOn_const (c := v_dir u)).mul
          ((ContDiffOn.sum fun τ _ => ((hchr τ u a).mul (hJ2 τ b)).add ((hchr τ u b).mul (hJ2 a τ))).add
           (ContDiffOn.sum fun p _ =>
             (ContDiffOn.sum fun s _ => (hriem b a u s).mul (hinv s p)).mul (hJ1 p)))
    rw [contDiffOn_pi]
    intro k
    fin_cases k
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hkop1 0
    · exact hkop1 1
    · exact hkop1 2
    · exact hkop1 3
    · exact hkop2 0 0
    · exact hkop2 0 1
    · exact hkop2 0 2
    · exact hkop2 0 3
    · exact hkop2 1 0
    · exact hkop2 1 1
    · exact hkop2 1 2
    · exact hkop2 1 3
    · exact hkop2 2 0
    · exact hkop2 2 1
    · exact hkop2 2 2
    · exact hkop2 2 3
    · exact hkop2 3 0
    · exact hkop2 3 1
    · exact hkop2 3 2
    · exact hkop2 3 3
  let B_init : Set Vec2 := euclidBall2 0 (2 * ρ₁)
  let K_x : Set Vec2 := euclidClosedBall2 0 (3 * ρ₁ / 2)
  have hKx_cpt : IsCompact K_x := isCompact_euclidClosedBall2 0 (3 * ρ₁ / 2)
  have hKx_sub_Binit : K_x ⊆ B_init := by
    intro x hx
    refine ⟨h2ρ₁_pos, ?_⟩
    have hle : euclidSqFin 2 (x - 0) ≤ (3 * ρ₁ / 2) ^ 2 := hx
    nlinarith [hρ₁_pos]
  have hBinit_sub_ρ : B_init ⊆ euclidBall2 0 ρ_x := by
    intro x hx
    rw [mem_euclidBall2_iff_norm h2ρ₁_pos] at hx
    rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
    linarith
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hUW_sub_Ω : stationaryCylinder4 (extDomain3 S P H) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx)
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    { open_domain := hUW_open
      smooth := fun a b => (hgΩ.smooth a b).mono hUW_sub_Ω
      lorentzian := fun z hz => hgΩ.lorentzian z (hUW_sub_Ω hz) }
  have hJ_UW_cd := contDiffOn_killingJet4 hgW hpflow.killing
  let φ_smin4 : Vec2 → Vec4 := fun x => spacetimePoint4 0 (φ_L x s_min)
  have hφ_smin4_cd : ContDiff ℝ (⊤ : ℕ∞) φ_smin4 := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 => splitVec3 x s_min) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (coordCLM2 0).contDiff
      · exact (coordCLM2 1).contDiff
      · exact contDiff_const
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => q₀ + L.mulVec w) := by
      refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
      have hfn : (fun w : Vec3 => (L.mulVec w) i) =
          fun w : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j w := by
        ext w; simp [Matrix.mulVec, dotProduct, coordCLM3]
      rw [hfn]
      exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
    exact contDiff_spacetimePoint4.comp (contDiff_const.prodMk (h2.comp h1))
  have hmaps_smin : MapsTo φ_smin4 B_init (stationaryCylinder4 (extDomain3 S P H)) := by
    intro x hx
    refine (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ?_
    exact hbox.under_in_ext x (hBinit_sub_ρ hx) s_min
      ⟨by linarith [hs_min_Ioo.1], by linarith [hs_min_Ioo.2]⟩ (hs_min_lt_v x hx)
  let J_init : Vec2 → KillJet4 := fun x => killingJetSlice3 S Z (φ_L x s_min)
  have hJ_init1_cd : ∀ b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (J_init x).1 b) B_init :=
    fun b => (hJ_UW_cd.1 b).comp hφ_smin4_cd.contDiffOn hmaps_smin
  have hJ_init2_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (J_init x).2 a b) B_init :=
    fun a b => (hJ_UW_cd.2 a b).comp hφ_smin4_cd.contDiffOn hmaps_smin
  have hJ_init_sq_cont : ContinuousOn (fun x => killJetSq4 (J_init x)) K_x := by
    unfold killJetSq4
    refine (continuousOn_finsetSum _ fun b _ => ?_).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_)
    · exact (((hJ_init1_cd b).continuousOn).mono hKx_sub_Binit).pow 2
    · exact (((hJ_init2_cd a b).continuousOn).mono hKx_sub_Binit).pow 2
  have hKx_ne : K_x.Nonempty :=
    ⟨0, by
      show euclidSqFin 2 ((0 : Vec2) - 0) ≤ (3 * ρ₁ / 2) ^ 2
      rw [sub_self, euclidSq2_zero]; exact sq_nonneg _⟩
  obtain ⟨x_m0, _, hx_m0_max⟩ := hKx_cpt.exists_isMaxOn hKx_ne hJ_init_sq_cont
  let M_init : ℝ := max 1 (killJetSq4 (J_init x_m0))
  have hM_init_ge1 : 1 ≤ M_init := le_max_left _ _
  have hM_init_bd : ∀ x ∈ K_x, killJetSq4 (J_init x) ≤ M_init :=
    fun x hx => (hx_m0_max hx).trans (le_max_right _ _)
  let K_box : Set (Vec2 × ℝ) := K_x ×ˢ Icc (-δ₁) δ₁
  have hKbox_cpt : IsCompact K_box := hKx_cpt.prod isCompact_Icc
  have hKbox_ne : K_box.Nonempty := hKx_ne.prod ⟨0, by linarith, by linarith⟩
  let pt_box : Vec2 × ℝ → Vec4 := fun p => spacetimePoint4 0 (φ_L p.1 p.2)
  have hpt_box_cont : Continuous pt_box := by
    have h1 : Continuous (fun p : Vec2 × ℝ => splitVec3 p.1 p.2) := continuous_splitVec3
    have h2 : Continuous (fun w : Vec3 => q₀ + L.mulVec w) :=
      (linearChartHomeomorph3 q₀ L hbox.det_unit).continuous
    exact contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk (h2.comp h1))
  have hmaps_Kbox : MapsTo pt_box K_box (stationaryCylinder4 S.Ω₃) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr ?_
    exact S.Q_sub_Ω₃
      (hbox.box_in_erg x (hBinit_sub_ρ (hKx_sub_Binit hx)) s
        ⟨lt_of_lt_of_le (neg_lt_neg hδ₁_lt) hs.1, lt_of_le_of_lt hs.2 hδ₁_lt⟩).1.1
  have hMc_cont : ContinuousOn (fun p => kostantCoeffBound4 S.g (pt_box p)) K_box :=
    (continuousOn_kostantCoeffBound4 hgΩ).comp hpt_box_cont.continuousOn hmaps_Kbox
  obtain ⟨p_mc, _, hp_mc_max⟩ := hKbox_cpt.exists_isMaxOn hKbox_ne hMc_cont
  let M_c : ℝ := max 1 (kostantCoeffBound4 S.g (pt_box p_mc))
  have hMc_ge1 : 1 ≤ M_c := le_max_left _ _
  have hMc_bd : ∀ x ∈ K_x, ∀ s ∈ Icc (-δ₁) δ₁,
      kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x s)) ≤ M_c := by
    intro x hx s hs
    have hmem : (x, s) ∈ K_box := ⟨hx, hs⟩
    exact (hp_mc_max hmem).trans (le_max_right _ _)
  let V_max : ℝ := 1 + ∑ u : Fin 4, |v_dir u|
  have hV_nn : 0 ≤ V_max := by
    dsimp [V_max]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hv_dir_le : ∀ u : Fin 4, |v_dir u| ≤ V_max := by
    intro u; dsimp [V_max]
    have := Finset.single_le_sum (f := fun w : Fin 4 => |v_dir w|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    linarith
  let R_sq : ℝ := Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init + 1
  have hR_sq_pos : 0 < R_sq := by
    dsimp [R_sq]
    have : 0 ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    linarith
  let K_23 : Set (Fin 23 → ℝ) :=
    {z | unpackX23 z ∈ K_x ∧ unpackS23 z ∈ Icc (-δ₁) δ₁ ∧
      killJetSq4 (unpackJet23 z) ≤ 2 * R_sq}
  have hcont_Jsq23 : Continuous (fun z : Fin 23 → ℝ => killJetSq4 (unpackJet23 z)) := by
    unfold killJetSq4 unpackJet23
    exact (continuous_finsetSum Finset.univ fun b : Fin 4 => fun _ =>
        (continuous_apply (⟨b.1 + 3, by omega⟩ : Fin 23)).pow 2).add
      (continuous_finsetSum Finset.univ fun a : Fin 4 => fun _ =>
        continuous_finsetSum Finset.univ fun b : Fin 4 => fun _ =>
          (continuous_apply (⟨7 + 4 * a.1 + b.1, by omega⟩ : Fin 23)).pow 2)
  have hK23_closed : IsClosed K_23 := by
    have hKx_cl : IsClosed K_x := hKx_cpt.isClosed
    have h1 : IsClosed {z : Fin 23 → ℝ | unpackX23 z ∈ K_x} := hKx_cl.preimage hcont_X23
    have h2 : IsClosed {z : Fin 23 → ℝ | unpackS23 z ∈ Icc (-δ₁) δ₁} :=
      isClosed_Icc.preimage hcont_S23
    have h3 : IsClosed {z : Fin 23 → ℝ | killJetSq4 (unpackJet23 z) ≤ 2 * R_sq} :=
      isClosed_le hcont_Jsq23 continuous_const
    exact (h1.inter (h2.inter h3))
  have hK23_bdd : Bornology.IsBounded K_23 := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let B_bound : ℝ := (3 * ρ₁ / 2) + δ₁ + Real.sqrt (2 * R_sq) + 1
    have hB_nn : 0 ≤ B_bound := by
      dsimp [B_bound]; linarith [hρ₁_pos, hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
    refine ⟨B_bound, fun z ⟨hzX, hzS, hzJ⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro k
    rw [Real.norm_eq_abs]
    have h3ρ_nn : 0 ≤ 3 * ρ₁ / 2 := by linarith [hρ₁_pos]
    by_cases hk3 : k.1 < 3
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have h0 : (z 0) ^ 2 ≤ (3 * ρ₁ / 2) ^ 2 := by
          have hx := hzX; unfold K_x euclidClosedBall2 euclidSqFin at hx
          simp only [Fin.sum_univ_two, sub_zero] at hx
          change (z 0) ^ 2 + (z 1) ^ 2 ≤ _ at hx
          linarith [sq_nonneg (z 1)]
        have habs : |z 0| ≤ 3 * ρ₁ / 2 := by
          have := Real.sqrt_le_sqrt h0
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h3ρ_nn] at this
        dsimp [B_bound]; linarith [hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
      · have h1 : (z 1) ^ 2 ≤ (3 * ρ₁ / 2) ^ 2 := by
          have hx := hzX; unfold K_x euclidClosedBall2 euclidSqFin at hx
          simp only [Fin.sum_univ_two, sub_zero] at hx
          change (z 0) ^ 2 + (z 1) ^ 2 ≤ _ at hx
          linarith [sq_nonneg (z 0)]
        have habs : |z 1| ≤ 3 * ρ₁ / 2 := by
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h3ρ_nn] at this
        dsimp [B_bound]; linarith [hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
      · have habs : |z 2| ≤ δ₁ := abs_le.mpr hzS
        dsimp [B_bound]; linarith [hρ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
    · have hsq : (z k) ^ 2 ≤ 2 * R_sq := by
        refine le_trans ?_ hzJ
        unfold killJetSq4
        by_cases hk7 : k.1 < 7
        · let b : Fin 4 := ⟨k.1 - 3, by omega⟩
          have hzb : z k = (unpackJet23 z).1 b := by
            dsimp [unpackJet23, b]; congr 1; ext; dsimp; omega
          rw [hzb]
          exact le_trans
            (Finset.single_le_sum (f := fun c : Fin 4 => ((unpackJet23 z).1 c) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
            (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        · let a : Fin 4 := ⟨(k.1 - 7) / 4, by omega⟩
          let b : Fin 4 := ⟨(k.1 - 7) % 4, by omega⟩
          have hzab : z k = (unpackJet23 z).2 a b := by
            dsimp [unpackJet23, a, b]; congr 1; ext; dsimp; omega
          rw [hzab]
          have h1 : ((unpackJet23 z).2 a b) ^ 2 ≤ ∑ c : Fin 4, ((unpackJet23 z).2 a c) ^ 2 :=
            Finset.single_le_sum (f := fun c : Fin 4 => ((unpackJet23 z).2 a c) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
          have h2 : (∑ c : Fin 4, ((unpackJet23 z).2 a c) ^ 2) ≤
              ∑ d : Fin 4, ∑ c : Fin 4, ((unpackJet23 z).2 d c) ^ 2 :=
            Finset.single_le_sum
              (f := fun d : Fin 4 => ∑ c : Fin 4, ((unpackJet23 z).2 d c) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          exact le_trans (le_trans h1 h2)
            (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have habs : |z k| ≤ Real.sqrt (2 * R_sq) := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at this
      dsimp [B_bound]; linarith [hρ₁_pos, hδ₁_pos]
  have hK23_cpt : IsCompact K_23 := Metric.isCompact_of_isClosed_isBounded hK23_closed hK23_bdd
  have hK23_sub : K_23 ⊆ U_23 := by
    rintro z ⟨hzX, hzS, _⟩
    exact ⟨hBinit_sub_ρ (hKx_sub_Binit hzX),
      ⟨lt_of_lt_of_le (neg_lt_neg hδ₁_lt) hzS.1, lt_of_le_of_lt hzS.2 hδ₁_lt⟩⟩
  obtain ⟨V₁, F_cut, Φ_cut, hV₁_open, hK23_V₁, _, _, hFcut_eq, hΦcut_cd, hΦcut_zero, _,
    hΦcut_hd⟩ := exists_global_cutoff_ode_flow_fin hU23_open hK23_cpt hK23_sub hF23_cd
  let z_init : Vec2 → (Fin 23 → ℝ) := fun x => pack23 x s_min (J_init x)
  let J_tilde : Vec2 → ℝ → KillJet4 :=
    fun x s => unpackJet23 (Φ_cut (s - s_min) (z_init x))
  have hz_init_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_init B_init := by
    rw [contDiffOn_pi]
    intro k
    fin_cases k
    · exact (coordCLM2 0).contDiff.contDiffOn
    · exact (coordCLM2 1).contDiff.contDiffOn
    · exact contDiffOn_const
    · exact hJ_init1_cd 0
    · exact hJ_init1_cd 1
    · exact hJ_init1_cd 2
    · exact hJ_init1_cd 3
    · exact hJ_init2_cd 0 0
    · exact hJ_init2_cd 0 1
    · exact hJ_init2_cd 0 2
    · exact hJ_init2_cd 0 3
    · exact hJ_init2_cd 1 0
    · exact hJ_init2_cd 1 1
    · exact hJ_init2_cd 1 2
    · exact hJ_init2_cd 1 3
    · exact hJ_init2_cd 2 0
    · exact hJ_init2_cd 2 1
    · exact hJ_init2_cd 2 2
    · exact hJ_init2_cd 2 3
    · exact hJ_init2_cd 3 0
    · exact hJ_init2_cd 3 1
    · exact hJ_init2_cd 3 2
    · exact hJ_init2_cd 3 3
  have hB1_sub_Kx : euclidBall2 0 ρ₁ ⊆ K_x := by
    intro x hx
    show euclidSqFin 2 (x - 0) ≤ (3 * ρ₁ / 2) ^ 2
    have hlt : euclidSqFin 2 (x - 0) < ρ₁ ^ 2 := hx.2
    nlinarith [hlt, hρ₁_pos]
  have hB1_sub_Binit : euclidBall2 0 ρ₁ ⊆ B_init :=
    fun _ hx => hKx_sub_Binit (hB1_sub_Kx hx)
  have hΦ_comp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec2 × ℝ => Φ_cut (p.2 - s_min) (z_init p.1))
      (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (p.2 - s_min, z_init p.1))
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec2 × ℝ => p.2 - s_min)
          (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) :=
        (contDiff_snd.sub contDiff_const).contDiffOn
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec2 × ℝ => z_init p.1)
          (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) :=
        (hz_init_cd.mono hB1_sub_Binit).comp contDiff_fst.contDiffOn fun p hp => hp.1
      exact h1.prodMk h2
    exact hΦcut_cd.comp_contDiffOn harg
  have htraj_in_K23 : ∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Icc (-δ₁) δ₁,
      Φ_cut (s - s_min) (z_init x) ∈ K_23 ∧
      unpackX23 (Φ_cut (s - s_min) (z_init x)) = x ∧
      unpackS23 (Φ_cut (s - s_min) (z_init x)) = s := by
    intro x hx
    have hx_Kx : x ∈ K_x := hB1_sub_Kx hx
    have hz0_K23 : z_init x ∈ K_23 := by
      obtain ⟨hX0, hS0, hJ0⟩ := unpack_pack23 x s_min (J_init x)
      refine ⟨by rw [hX0]; exact hx_Kx, ?_, ?_⟩
      · rw [hS0]; exact ⟨le_of_lt hs_min_Ioo.1, by linarith [hs_min_Ioo.2, hδ₁_pos]⟩
      · rw [hJ0]
        have := hM_init_bd x hx_Kx
        have hexp1 : 1 ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) (by linarith [hMc_ge1]))
            (by linarith [hδ₁_pos]))
        have hM_le_R : M_init ≤ R_sq := by
          dsimp [R_sq]; nlinarith [hM_init_ge1, hexp1]
        linarith [hR_sq_pos]
    have hsmin_Icc : s_min ∈ Icc (-δ₁) δ₁ :=
      ⟨le_of_lt hs_min_Ioo.1, by linarith [hs_min_Ioo.2, hδ₁_pos]⟩
    have hseg_props : ∀ s_end ∈ Icc (-δ₁) δ₁,
        (∀ r ∈ uIcc s_min s_end, Φ_cut (r - s_min) (z_init x) ∈ V₁) →
        ∀ r ∈ uIcc s_min s_end,
          unpackX23 (Φ_cut (r - s_min) (z_init x)) = x ∧
          unpackS23 (Φ_cut (r - s_min) (z_init x)) = r ∧
          killJetSq4 (J_tilde x r) ≤ R_sq - 1 := by
      intro s_end hs_end hall_V₁
      have huIcc_sub : uIcc s_min s_end ⊆ Icc (-δ₁) δ₁ := by
        intro r hr
        exact ⟨le_trans (le_min hsmin_Icc.1 hs_end.1) hr.1,
               le_trans hr.2 (max_le hsmin_Icc.2 hs_end.2)⟩
      have hhd_on : ∀ r ∈ uIcc s_min s_end, ∀ k : Fin 23,
          HasDerivAt (fun u => Φ_cut (u - s_min) (z_init x) k)
            (F_23 (Φ_cut (r - s_min) (z_init x)) k) r := by
        intro r hr k
        have h1 := hΦcut_hd (r - s_min) (z_init x) k
        rw [hFcut_eq _ (hall_V₁ r hr)] at h1
        have hsub : HasDerivAt (fun u => u - s_min) 1 r := by
          simpa using (hasDerivAt_id r).sub_const s_min
        have hc := h1.comp r hsub
        simpa [Function.comp_def] using hc
      have hX_eq : ∀ r ∈ uIcc s_min s_end, unpackX23 (Φ_cut (r - s_min) (z_init x)) = x := by
        intro r hr
        have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
        ext a; fin_cases a
        · have h0 : Φ_cut (s_min - s_min) (z_init x) 0 = x 0 := by
            rw [sub_self, hΦcut_zero]; rfl
          have hconst : ∀ u ∈ uIcc s_min r,
              HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 0) 0 u := by
            intro u hu; simpa [F_23, pack23] using hhd_on u (hsub_r hu) 0
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun w => Φ_cut (w - s_min) (z_init x) 0) (f' := fun _ => (0 : ℝ)) (C := 0)
            (fun u hu => (hconst u hu).hasDerivWithinAt)
            (fun _ _ => by simp) (convex_uIcc s_min r) left_mem_uIcc right_mem_uIcc
          simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
          exact hmvt.trans h0
        · have h1 : Φ_cut (s_min - s_min) (z_init x) 1 = x 1 := by
            rw [sub_self, hΦcut_zero]; rfl
          have hconst : ∀ u ∈ uIcc s_min r,
              HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 1) 0 u := by
            intro u hu; simpa [F_23, pack23] using hhd_on u (hsub_r hu) 1
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun w => Φ_cut (w - s_min) (z_init x) 1) (f' := fun _ => (0 : ℝ)) (C := 0)
            (fun u hu => (hconst u hu).hasDerivWithinAt)
            (fun _ _ => by simp) (convex_uIcc s_min r) left_mem_uIcc right_mem_uIcc
          simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
          exact hmvt.trans h1
      have hS_eq : ∀ r ∈ uIcc s_min s_end, unpackS23 (Φ_cut (r - s_min) (z_init x)) = r := by
        intro r hr
        have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
        have h2 : Φ_cut (s_min - s_min) (z_init x) 2 - s_min = 0 := by
          rw [sub_self, hΦcut_zero]; simp [z_init, pack23]
        have hconst : ∀ u ∈ uIcc s_min r,
            HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 2 - w) 0 u := by
          intro u hu
          have hd2 : HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 2) 1 u := by
            simpa [F_23, pack23] using hhd_on u (hsub_r hu) 2
          simpa [sub_self] using hd2.fun_sub (hasDerivAt_id u)
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun w => Φ_cut (w - s_min) (z_init x) 2 - w) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun u hu => (hconst u hu).hasDerivWithinAt)
          (fun _ _ => by simp) (convex_uIcc s_min r) left_mem_uIcc right_mem_uIcc
        simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
        rw [h2] at hmvt
        dsimp [unpackS23]; linarith [hmvt]
      intro r hr
      have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
      refine ⟨hX_eq r hr, hS_eq r hr, ?_⟩
      have hgr := kostant_ode_gronwall_uIcc
        (g := S.g) (γ := fun u => spacetimePoint4 0 (φ_L x u)) (γ' := fun _ => v_dir)
        (J := fun u => J_tilde x u) (t₀ := s_min) (t₁ := r) (M_c := M_c) (V_max := V_max)
        (fun u hu => hMc_bd x hx_Kx u (huIcc_sub (hsub_r hu)))
        hV_nn (fun _ _ => hv_dir_le)
        (fun u hu b => by
          have hk := hhd_on u (hsub_r hu) ⟨b.1 + 3, by omega⟩
          have hpt : pt4_23 (Φ_cut (u - s_min) (z_init x)) = spacetimePoint4 0 (φ_L x u) := by
            dsimp [pt4_23]; rw [hX_eq u (hsub_r hu), hS_eq u (hsub_r hu)]
          fin_cases b <;> simpa [Function.comp_def, J_tilde, unpackJet23, F_23, pack23, hpt, φ_L, v_dir] using hk)
        (fun u hu a b => by
          have hk := hhd_on u (hsub_r hu) ⟨7 + 4 * a.1 + b.1, by omega⟩
          have hpt : pt4_23 (Φ_cut (u - s_min) (z_init x)) = spacetimePoint4 0 (φ_L x u) := by
            dsimp [pt4_23]; rw [hX_eq u (hsub_r hu), hS_eq u (hsub_r hu)]
          fin_cases a <;> fin_cases b <;>
            simpa [J_tilde, unpackJet23, F_23, pack23, hpt] using hk)
      have hJ_smin : J_tilde x s_min = J_init x := by
        dsimp [J_tilde]; rw [sub_self, hΦcut_zero]; exact (unpack_pack23 x s_min (J_init x)).2.2
      rw [hJ_smin] at hgr
      have hr_Icc : r ∈ Icc (-δ₁) δ₁ := huIcc_sub hr
      have habs_le : |r - s_min| ≤ 2 * δ₁ := by
        rw [abs_le]; constructor <;> linarith [hr_Icc.1, hr_Icc.2, hsmin_Icc.1, hsmin_Icc.2]
      have hexp_le : Real.exp ((2000 * V_max * M_c) * |r - s_min|) ≤
          Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le
          (mul_nonneg (by positivity) (by linarith [hMc_ge1])))
      calc killJetSq4 (J_tilde x r)
          ≤ Real.exp ((2000 * V_max * M_c) * |r - s_min|) * killJetSq4 (J_init x) := hgr
        _ ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init :=
            mul_le_mul hexp_le (hM_init_bd x hx_Kx) (killJetSq4_nonneg _)
              (le_of_lt (Real.exp_pos _))
        _ = R_sq - 1 := by dsimp [R_sq]; ring
    intro s hs
    have hIseg_sub : uIcc s_min s ⊆ Icc (-δ₁) δ₁ := by
      intro r hr
      exact ⟨le_trans (le_min hsmin_Icc.1 hs.1) hr.1,
             le_trans hr.2 (max_le hsmin_Icc.2 hs.2)⟩
    let γ_s : ℝ → ℝ := fun t => s_min + t * (s - s_min)
    have hγ_s_cont : Continuous γ_s := continuous_const.add (continuous_id.mul continuous_const)
    have hγ_s_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_s t ∈ uIcc s_min s := by
      intro t ht
      have hconv : γ_s t = (1 - t) * s_min + t * s := by dsimp [γ_s]; ring
      rw [hconv]
      exact convex_uIcc s_min s left_mem_uIcc right_mem_uIcc (by linarith [ht.2]) ht.1 (by ring)
    have hγ_uIcc : ∀ t ∈ Icc (0 : ℝ) 1, uIcc s_min (γ_s t) = γ_s '' Icc 0 t := by
      intro t ht
      rcases le_total s_min s with hle | hge
      · have hnonneg : 0 ≤ s - s_min := sub_nonneg.mpr hle
        have h1 : s_min ≤ γ_s t := by dsimp [γ_s]; nlinarith [ht.1]
        rw [uIcc_of_le h1]
        ext w; constructor
        · intro hw
          by_cases h0 : s = s_min
          · refine ⟨0, ⟨le_refl 0, ht.1⟩, ?_⟩
            dsimp [γ_s] at hw ⊢; subst h0; simp at hw; linarith [hw]
          · have hpos : 0 < s - s_min := lt_of_le_of_ne hnonneg (Ne.symm (sub_ne_zero.mpr h0))
            refine ⟨(w - s_min) / (s - s_min), ⟨div_nonneg (sub_nonneg.mpr hw.1) hnonneg, ?_⟩, ?_⟩
            · rw [div_le_iff₀ hpos]; dsimp [γ_s] at hw; linarith [hw.2]
            · dsimp [γ_s]; field_simp [ne_of_gt hpos]; ring
        · rintro ⟨u, hu, rfl⟩
          dsimp [γ_s]
          exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · have hnonpos : s - s_min ≤ 0 := sub_nonpos.mpr hge
        have h1 : γ_s t ≤ s_min := by dsimp [γ_s]; nlinarith [ht.1]
        rw [uIcc_of_ge h1]
        ext w; constructor
        · intro hw
          by_cases h0 : s = s_min
          · refine ⟨0, ⟨le_refl 0, ht.1⟩, ?_⟩
            dsimp [γ_s] at hw ⊢; subst h0; simp at hw; linarith [hw]
          · have hneg : s - s_min < 0 := lt_of_le_of_ne hnonpos (sub_ne_zero.mpr h0)
            refine ⟨(w - s_min) / (s - s_min), ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hw.2) hnonpos, ?_⟩, ?_⟩
            · rw [div_le_iff_of_neg hneg]; dsimp [γ_s] at hw; linarith [hw.1]
            · dsimp [γ_s]; field_simp [ne_of_lt hneg]; ring
        · rintro ⟨u, hu, rfl⟩
          dsimp [γ_s]
          exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    by_cases hall_V : ∀ t ∈ Icc (0 : ℝ) 1, Φ_cut (γ_s t - s_min) (z_init x) ∈ V₁
    · have hall_Iseg : ∀ r ∈ uIcc s_min s, Φ_cut (r - s_min) (z_init x) ∈ V₁ := by
        have himg := hγ_uIcc 1 ⟨zero_le_one, le_refl 1⟩
        have hγ1 : γ_s 1 = s := by dsimp [γ_s]; ring
        rw [hγ1] at himg; rw [himg]
        rintro _ ⟨t, ht, rfl⟩; exact hall_V t ht
      have hp := hseg_props s hs hall_Iseg s right_mem_uIcc
      exact ⟨⟨by rw [hp.1]; exact hx_Kx, by rw [hp.2.1]; exact hs,
        by change killJetSq4 (J_tilde x s) ≤ 2 * R_sq; linarith [hp.2.2, hR_sq_pos]⟩,
        hp.1, hp.2.1⟩
    · exfalso
      push Not at hall_V
      obtain ⟨t0, ht0_Icc, ht0_notV⟩ := hall_V
      let F_notV : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun t => Φ_cut (γ_s t - s_min) (z_init x)) ⁻¹' V₁ᶜ
      have hF_closed : IsClosed F_notV :=
        isClosed_Icc.inter (hV₁_open.isClosed_compl.preimage
          (hΦcut_cd.continuous.comp ((hγ_s_cont.sub continuous_const).prodMk continuous_const)))
      have hF_ne : F_notV.Nonempty := ⟨t0, ht0_Icc, ht0_notV⟩
      have hF_bdd : BddBelow F_notV := ⟨0, fun t ht => ht.1.1⟩
      let t_star : ℝ := sInf F_notV
      have ht_star_mem : t_star ∈ F_notV := hF_closed.csInf_mem hF_ne hF_bdd
      have ht_star_pos : 0 < t_star := by
        refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 => ?_
        have hmem := ht_star_mem.2
        rw [← h0] at hmem
        apply hmem
        change Φ_cut (γ_s 0 - s_min) (z_init x) ∈ V₁
        have hγ0 : γ_s 0 = s_min := by dsimp [γ_s]; ring
        rw [hγ0, sub_self, hΦcut_zero]
        exact hK23_V₁ hz0_K23
      have h_lt_in_K23 : ∀ n : ℕ,
          let t_n : ℝ := t_star * (1 - 1 / ((n : ℝ) + 2))
          Φ_cut (γ_s t_n - s_min) (z_init x) ∈ K_23 := by
        intro n t_n
        have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos_den
        have hfrac_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos_den]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have htn_nonneg : 0 ≤ t_n := mul_nonneg (le_of_lt ht_star_pos) (by linarith)
        have htn_lt : t_n < t_star := by dsimp [t_n]; nlinarith [ht_star_pos, hfrac_pos]
        have htn_Icc : t_n ∈ Icc (0 : ℝ) 1 :=
          ⟨htn_nonneg, le_trans (le_of_lt htn_lt) ht_star_mem.1.2⟩
        have hall_V_tn : ∀ r ∈ uIcc s_min (γ_s t_n), Φ_cut (r - s_min) (z_init x) ∈ V₁ := by
          rw [hγ_uIcc t_n htn_Icc]
          rintro _ ⟨u, hu, rfl⟩
          by_contra hu_notV
          have hu_F : u ∈ F_notV := ⟨⟨hu.1, le_trans hu.2 htn_Icc.2⟩, hu_notV⟩
          have hle_inf : t_star ≤ u := csInf_le hF_bdd hu_F
          linarith [hu.2, htn_lt]
        have hγtn_Icc : γ_s t_n ∈ Icc (-δ₁) δ₁ := hIseg_sub (hγ_s_mem t_n htn_Icc)
        have hp := hseg_props (γ_s t_n) hγtn_Icc hall_V_tn (γ_s t_n) right_mem_uIcc
        exact ⟨by rw [hp.1]; exact hx_Kx, by rw [hp.2.1]; exact hγtn_Icc,
          by change killJetSq4 (J_tilde x (γ_s t_n)) ≤ 2 * R_sq; linarith [hp.2.2, hR_sq_pos]⟩
      have htn_tend : Tendsto (fun n : ℕ => t_star * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 t_star) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := t_star)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa using h2
      have hlim_K23 : Φ_cut (γ_s t_star - s_min) (z_init x) ∈ K_23 :=
        hK23_closed.mem_of_tendsto
          ((hΦcut_cd.continuous.comp ((hγ_s_cont.sub continuous_const).prodMk continuous_const)).tendsto
            t_star |>.comp htn_tend)
          (Eventually.of_forall h_lt_in_K23)
      exact ht_star_mem.2 (hK23_V₁ hlim_K23)
  refine ⟨ρ₁, δ₁, J_tilde, hρ₁_pos, hρ₁_lt, hδ₁_pos, hδ₁_lt,
    fun x hx => hv_le_2ρ₁ x (by
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos]; linarith),
    fun b => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
      ⟨b.1 + 3, by omega⟩).contDiff).comp_contDiffOn hΦ_comp_cd),
    fun a b => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
      ⟨7 + 4 * a.1 + b.1, by omega⟩).contDiff).comp_contDiffOn hΦ_comp_cd),
    ?_, ?_⟩
  · intro x hx s hs
    have hs_Icc : s ∈ Icc (-δ₁) δ₁ := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    obtain ⟨hK, hX, hS⟩ := htraj_in_K23 x hx s hs_Icc
    have hV1 : Φ_cut (s - s_min) (z_init x) ∈ V₁ := hK23_V₁ hK
    have hpt : pt4_23 (Φ_cut (s - s_min) (z_init x)) = spacetimePoint4 0 (φ_L x s) := by
      dsimp [pt4_23]; rw [hX, hS]
    have hsub : HasDerivAt (fun r => r - s_min) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s_min
    refine ⟨fun b => ?_, fun a b => ?_⟩
    · have hk := (hΦcut_hd (s - s_min) (z_init x) ⟨b.1 + 3, by omega⟩).comp s hsub
      rw [hFcut_eq _ hV1] at hk
      fin_cases b <;> simpa [Function.comp_def, J_tilde, unpackJet23, F_23, pack23, hpt, φ_L, v_dir] using hk
    · have hk := (hΦcut_hd (s - s_min) (z_init x) ⟨7 + 4 * a.1 + b.1, by omega⟩).comp s hsub
      rw [hFcut_eq _ hV1] at hk
      fin_cases a <;> fin_cases b <;>
        simpa [Function.comp_def, J_tilde, unpackJet23, F_23, pack23, hpt, φ_L, v_dir] using hk
  · intro x hx s hs
    have hx_2 : x ∈ euclidBall2 0 (2 * ρ₁) := by
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos]; linarith
    have hvx_le : |v x| ≤ δ₁ / 3 := hv_le_2ρ₁ x hx_2
    have hvx_lt_δ₁ : v x < δ₁ := by linarith [(abs_le.mp hvx_le).2, hδ₁_pos]
    have hsmin_Ioo_v : s_min ∈ Ioo (-δ₁) (v x) := ⟨hs_min_Ioo.1, hs_min_lt_v x hx_2⟩
    have huIcc_v : ∀ r ∈ uIcc s_min s, r ∈ Ioo (-δ₁) (v x) :=
      fun r hr => ⟨lt_of_lt_of_le (lt_min hsmin_Ioo_v.1 hs.1) hr.1,
                   lt_of_le_of_lt hr.2 (max_lt hsmin_Ioo_v.2 hs.2)⟩
    let J_diff : ℝ → KillJet4 :=
      fun r => J_tilde x r - killingJetSlice3 S Z (φ_L x r)
    have hdiff_smin : J_diff s_min = 0 := by
      dsimp [J_diff, J_tilde]
      rw [sub_self, hΦcut_zero, (unpack_pack23 x s_min (J_init x)).2.2]
      exact sub_self _
    have hγ_hd : ∀ r : ℝ, ∀ μ : Fin 4,
        HasDerivAt (fun u => spacetimePoint4 0 (φ_L x u) μ) (v_dir μ) r := by
      intro r μ
      refine Fin.cases ?_ ?_ μ
      · simpa [spacetimePoint4, v_dir] using hasDerivAt_const r (0 : ℝ)
      · intro i
        have hfn : (fun u => spacetimePoint4 0 (φ_L x u) i.succ) =
            fun u => (q₀ i + L i 0 * x 0 + L i 1 * x 1) + u * L i 2 := by
          ext u
          simp [spacetimePoint4, φ_L, splitVec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        have hv_i : v_dir i.succ = L i 2 := by
          simp [v_dir, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hfn, hv_i]
        simpa using ((hasDerivAt_id r).mul_const (L i 2)).const_add
          (q₀ i + L i 0 * x 0 + L i 1 * x 1)
    have hJ_ode_all : ∀ r ∈ uIcc s_min s,
        (∀ b : Fin 4,
          HasDerivAt (fun u => (J_diff u).1 b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_diff r)).1 b) r) ∧
        (∀ a b : Fin 4,
          HasDerivAt (fun u => (J_diff u).2 a b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_diff r)).2 a b) r) := by
      intro r hr
      have hr_v := huIcc_v r hr
      have hr_Ioo : r ∈ Ioo (-δ₁) δ₁ := ⟨hr_v.1, lt_trans hr_v.2 hvx_lt_δ₁⟩
      have hr_Icc : r ∈ Icc (-δ₁) δ₁ := ⟨le_of_lt hr_Ioo.1, le_of_lt hr_Ioo.2⟩
      obtain ⟨hK_r, hX_r, hS_r⟩ := htraj_in_K23 x hx r hr_Icc
      have hV1_r : Φ_cut (r - s_min) (z_init x) ∈ V₁ := hK23_V₁ hK_r
      have hpt_r : pt4_23 (Φ_cut (r - s_min) (z_init x)) = spacetimePoint4 0 (φ_L x r) := by
        dsimp [pt4_23]; rw [hX_r, hS_r]
      have hsub_r : HasDerivAt (fun u => u - s_min) 1 r := by
        simpa using (hasDerivAt_id r).sub_const s_min
      have htrue_UW : spacetimePoint4 0 (φ_L x r) ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hbox.under_in_ext x (hBinit_sub_ρ (hB1_sub_Binit hx)) r
            ⟨lt_trans (neg_lt_neg hδ₁_lt) hr_Ioo.1, lt_trans hr_Ioo.2 hδ₁_lt⟩ hr_v.2)
      obtain ⟨htrue1, htrue2⟩ :=
        killingJet4_hasDerivAt_curve hgW hpflow.killing htrue_UW (hγ_hd r)
      refine ⟨fun b => ?_, fun a b => ?_⟩
      · have h1 : HasDerivAt (fun u => (J_tilde x u).1 b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_tilde x r)).1 b) r := by
          have hk := (hΦcut_hd (r - s_min) (z_init x) ⟨b.1 + 3, by omega⟩).comp r hsub_r
          rw [hFcut_eq _ hV1_r] at hk
          fin_cases b <;> simpa [Function.comp_def, J_tilde, unpackJet23, F_23, pack23, hpt_r, φ_L, v_dir] using hk
        have hd := h1.sub (htrue1 b)
        rw [kostantTransportOp4_sub]
        exact hd
      · have h1 : HasDerivAt (fun u => (J_tilde x u).2 a b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_tilde x r)).2 a b) r := by
          have hk := (hΦcut_hd (r - s_min) (z_init x) ⟨7 + 4 * a.1 + b.1, by omega⟩).comp r hsub_r
          rw [hFcut_eq _ hV1_r] at hk
          fin_cases a <;> fin_cases b <;>
            simpa [Function.comp_def, J_tilde, unpackJet23, F_23, pack23, hpt_r, φ_L, v_dir] using hk
        have hd := h1.sub (htrue2 a b)
        rw [kostantTransportOp4_sub]
        exact hd
    have hgr_diff := kostant_ode_gronwall_uIcc
      (g := S.g) (γ := fun u => spacetimePoint4 0 (φ_L x u)) (γ' := fun _ => v_dir)
      (J := J_diff) (t₀ := s_min) (t₁ := s) (M_c := M_c) (V_max := V_max)
      (fun r hr => hMc_bd x (hB1_sub_Kx hx) r
        ⟨le_of_lt (huIcc_v r hr).1, le_of_lt (lt_trans (huIcc_v r hr).2 hvx_lt_δ₁)⟩)
      hV_nn (fun _ _ => hv_dir_le)
      (fun r hr => (hJ_ode_all r hr).1)
      (fun r hr => (hJ_ode_all r hr).2)
    rw [hdiff_smin, (killJetSq4_eq_zero_iff 0).mpr rfl, mul_zero] at hgr_diff
    have h0 : killJetSq4 (J_diff s) = 0 := le_antisymm hgr_diff (killJetSq4_nonneg _)
    exact sub_eq_zero.mp ((killJetSq4_eq_zero_iff _).mp h0)

/-- Continuity propagation of `0`-th, `1`-st, and `2`-nd partial derivatives from the open
subgraph `{z ∈ B_z | z 2 < v_S (z 1)}` up to `{z ∈ B_z | z 2 ≤ v_S (z 1)}` on an open box
`B_z = (-δ_ϕ, δ_ϕ) × (-r_y, r_y) × (-r_s, r_s)`. -/
private lemma eq_and_pderiv3_eq_on_le_of_lt
    {δ_ϕ r_y r_s : ℝ} {v_S : ℝ → ℝ}
    (hv_cont : ContinuousOn v_S (Ioo (-r_y) r_y))
    {F G : Vec3 → ℝ}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (heq_lt : ∀ z : Vec3,
      z 0 ∈ Ioo (-δ_ϕ) δ_ϕ → z 1 ∈ Ioo (-r_y) r_y → z 2 ∈ Ioo (-r_s) r_s →
      z 2 < v_S (z 1) → F z = G z)
    {z : Vec3}
    (hz0 : z 0 ∈ Ioo (-δ_ϕ) δ_ϕ) (hz1 : z 1 ∈ Ioo (-r_y) r_y) (hz2 : z 2 ∈ Ioo (-r_s) r_s)
    (hz_le : z 2 ≤ v_S (z 1)) :
    F z = G z ∧
    (∀ a : Fin 3, pderiv3 a F z = pderiv3 a G z) ∧
    (∀ a b : Fin 3, pderiv3 a (pderiv3 b F) z = pderiv3 a (pderiv3 b G) z) := by
  let B_z : Set Vec3 :=
    {w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  let U_lt : Set Vec3 := {w ∈ B_z | w 2 < v_S (w 1)}
  have hUlt_open : IsOpen U_lt := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwB, hw_lt⟩
    obtain ⟨ε₁, hε₁_pos, hB1⟩ := Metric.isOpen_iff.mp hBz_open w hwB
    let gap : ℝ := (v_S (w 1) - w 2) / 2
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    have hv_ca : ContinuousAt v_S (w 1) := hv_cont.continuousAt (isOpen_Ioo.mem_nhds hwB.2.1)
    obtain ⟨ε₂, hε₂_pos, hv_close⟩ := Metric.continuousAt_iff.mp hv_ca gap hgap_pos
    refine ⟨min ε₁ (min ε₂ gap), lt_min hε₁_pos (lt_min hε₂_pos hgap_pos), fun y hy => ?_⟩
    have hy_B : y ∈ B_z := hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    refine ⟨hy_B, ?_⟩
    have hdist_y : dist y w < min ε₂ gap :=
      lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    have hd1 : dist (y 1) (w 1) < ε₂ :=
      lt_of_le_of_lt (dist_le_pi_dist y w 1) (lt_of_lt_of_le hdist_y (min_le_left _ _))
    have hd2 : |y 2 - w 2| < gap := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_le_pi_dist y w 2) (lt_of_lt_of_le hdist_y (min_le_right _ _))
    have hvd : |v_S (y 1) - v_S (w 1)| < gap := by
      simpa [Real.dist_eq] using hv_close hd1
    have h1 := (abs_lt.mp hd2).2
    have h2 := (abs_lt.mp hvd).1
    dsimp [gap] at h1 h2; linarith
  have heq_on_Ult : ∀ w ∈ U_lt,
      F w = G w ∧
      (∀ a : Fin 3, pderiv3 a F w = pderiv3 a G w) ∧
      (∀ a b : Fin 3, pderiv3 a (pderiv3 b F) w = pderiv3 a (pderiv3 b G) w) := by
    intro w hw
    have hev : F =ᶠ[𝓝 w] G := by
      filter_upwards [hUlt_open.mem_nhds hw] with y ⟨hyB, hy_lt⟩
      exact heq_lt y hyB.1 hyB.2.1 hyB.2.2 hy_lt
    have hp1 : ∀ b : Fin 3, pderiv3 b F =ᶠ[𝓝 w] pderiv3 b G := by
      intro b
      filter_upwards [eventually_eventually_nhds.mpr hev] with y (hy : F =ᶠ[𝓝 y] G)
      change fderiv ℝ F y (basisVec3 b) = fderiv ℝ G y (basisVec3 b)
      rw [hy.fderiv_eq]
    refine ⟨hev.self_of_nhds, fun a => (hp1 a).self_of_nhds, fun a b => ?_⟩
    change fderiv ℝ (pderiv3 b F) w (basisVec3 a) = fderiv ℝ (pderiv3 b G) w (basisVec3 a)
    rw [(hp1 b).fderiv_eq]
  let δ_z : ℝ := z 2 - (-r_s)
  have hδz_pos : 0 < δ_z := by dsimp [δ_z]; linarith [hz2.1]
  let z_seq : ℕ → Vec3 := fun n => ![z 0, z 1, z 2 - δ_z / ((n : ℝ) + 2)]
  have hz_seq_mem : ∀ n : ℕ, z_seq n ∈ U_lt := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < δ_z / ((n : ℝ) + 2) := div_pos hδz_pos hden
    have hfrac_lt : δ_z / ((n : ℝ) + 2) < δ_z := by
      rw [div_lt_iff₀ hden]; nlinarith [hδz_pos, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨⟨hz0, hz1, ?_⟩, ?_⟩
    · dsimp [z_seq, δ_z]; constructor <;> linarith [hz2.2]
    · dsimp [z_seq]; linarith [hz_le]
  have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · dsimp [z_seq]
      have h0 : Tendsto (fun n : ℕ => δ_z / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := δ_z)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := z 2)).sub h0
  have hz_Bz : z ∈ B_z := ⟨hz0, hz1, hz2⟩
  have hlim_eq : ∀ {Φ₁ Φ₂ : Vec3 → ℝ},
      ContinuousOn Φ₁ B_z → ContinuousOn Φ₂ B_z →
      (∀ w ∈ U_lt, Φ₁ w = Φ₂ w) → Φ₁ z = Φ₂ z := by
    intro Φ₁ Φ₂ hc1 hc2 heq
    have ht1 : Tendsto (Φ₁ ∘ z_seq) atTop (𝓝 (Φ₁ z)) :=
      (hc1.continuousAt (hBz_open.mem_nhds hz_Bz)).tendsto.comp hz_tend
    have ht2 : Tendsto (Φ₂ ∘ z_seq) atTop (𝓝 (Φ₂ z)) :=
      (hc2.continuousAt (hBz_open.mem_nhds hz_Bz)).tendsto.comp hz_tend
    have hev : (Φ₁ ∘ z_seq) =ᶠ[atTop] (Φ₂ ∘ z_seq) :=
      Eventually.of_forall fun n => heq (z_seq n) (hz_seq_mem n)
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  refine ⟨hlim_eq hF_cd.continuousOn hG_cd.continuousOn (fun w hw => (heq_on_Ult w hw).1),
    fun a => hlim_eq (contDiffOn_pderiv3_top a hBz_open hF_cd).continuousOn
      (contDiffOn_pderiv3_top a hBz_open hG_cd).continuousOn
      (fun w hw => (heq_on_Ult w hw).2.1 a),
    fun a b => hlim_eq
      (contDiffOn_pderiv3_top a hBz_open (contDiffOn_pderiv3_top b hBz_open hF_cd)).continuousOn
      (contDiffOn_pderiv3_top a hBz_open (contDiffOn_pderiv3_top b hBz_open hG_cd)).continuousOn
      (fun w hw => (heq_on_Ult w hw).2.2 a b)⟩

/-- Along an open region `U_z` of `(ϕ, y, s)` flow coordinates where `∂_0 Ψ = Z₃ ∘ Ψ`,
`lieDerivMetric3 Z₃ h = 0`, and `∂_j ζ_i - ∂_i ζ_j = 2 ((∂_j ρ / ρ) ζ_i - (∂_i ρ / ρ) ζ_j)`,
the pullback metric `pullbackMetric3 h Ψ` satisfies `∂_0 (pullbackMetric3 h Ψ · a b) = 0` and
the exterior-derivative identity yielding `∂_y β_s = ∂_s β_y`. -/
private lemma flow_pullback_phi_deriv_and_closed_beta
    {h : Sym2Field3} {Ψ : Vec3 → Vec3} {Z₃ : VecField3} {ρ : Vec3 → ℝ}
    {U_z U_q : Set Vec3} (hU_z : IsOpen U_z) (hU_q : IsOpen U_q)
    (hmaps : MapsTo Ψ U_z U_q)
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U_z)
    (hZ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃ q i) U_q)
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ U_q)
    (hρ_pos : ∀ q ∈ U_q, 0 < ρ q)
    (hΨ_p0 : ∀ z ∈ U_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ w i) z = Z₃ (Ψ z) i)
    (hZ_kill : ∀ q ∈ U_q, ∀ i j : Fin 3, lieDerivMetric3 Z₃ h q i j = 0)
    (hK_curl : ∀ q ∈ U_q, ∀ j i : Fin 3,
      pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
        pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
        2 * ((pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q i -
             (pderiv3 i ρ q / ρ q) * covectorLower3 h Z₃ q j))
    {z : Vec3} (hz : z ∈ U_z) :
    (∀ a b : Fin 3, pderiv3 0 (fun w => pullbackMetric3 h Ψ w a b) z = 0) ∧
    (pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z -
      pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
      (pderiv3 1 (fun w => (ρ (Ψ w)) ^ 2) z / (ρ (Ψ z)) ^ 2) * pullbackMetric3 h Ψ z 2 0 -
      (pderiv3 2 (fun w => (ρ (Ψ w)) ^ 2) z / (ρ (Ψ z)) ^ 2) * pullbackMetric3 h Ψ z 1 0) := by
  have hq : Ψ z ∈ U_q := hmaps hz
  have hΨ_dz : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ w i) z := fun i =>
    (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hΨ_cd2 : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun w => Ψ w i) z := fun i =>
    ((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)
  have hh_dq : ∀ i j : Fin 3, DifferentiableAt ℝ (fun q => h q i j) (Ψ z) := fun i j =>
    (((hh_cd i j).contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hZ_dq : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => Z₃ q i) (Ψ z) := fun i =>
    (((hZ_cd i).contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hρ_dq : DifferentiableAt ℝ ρ (Ψ z) :=
    ((hρ_cd.contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_d : ∀ i a : Fin 3, DifferentiableAt ℝ (fun w => jacMatrix3 Ψ w i a) z := fun i a =>
    (((contDiffOn_jacMatrix3 hU_z hΨ_cd i a).contDiffAt (hU_z.mem_nhds hz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hJ0_deriv : ∀ a i : Fin 3,
      pderiv3 0 (fun w => jacMatrix3 Ψ w i a) z =
        ∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z) := by
    intro a i
    change pderiv3 0 (pderiv3 a (fun w => Ψ w i)) z = _
    rw [pderiv3_comm 0 a (hΨ_cd2 i)]
    have hev : pderiv3 0 (fun w => Ψ w i) =ᶠ[𝓝 z] fun w => Z₃ (Ψ w) i := by
      filter_upwards [hU_z.mem_nhds hz] with w hw
      exact hΨ_p0 w hw i
    have h1 : pderiv3 a (pderiv3 0 (fun w => Ψ w i)) z = pderiv3 a (fun w => Z₃ (Ψ w) i) z := by
      change fderiv ℝ (pderiv3 0 (fun w => Ψ w i)) z (basisVec3 a) =
        fderiv ℝ (fun w => Z₃ (Ψ w) i) z (basisVec3 a)
      rw [hev.fderiv_eq]
    rw [h1]
    exact pderiv3_comp_vec3 (hZ_dq i) hΨ_dz a
  have hh_comp_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w => h (Ψ w) i j) z := fun i j =>
    (hh_dq i j).comp z (differentiableAt_pi.mpr hΨ_dz)
  have hh_p0 : ∀ i j : Fin 3,
      pderiv3 0 (fun w => h (Ψ w) i j) z =
        ∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z) := by
    intro i j
    rw [pderiv3_comp_vec3 (hh_dq i j) hΨ_dz 0]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold jacMatrix3; simp only [Matrix.of_apply, hΨ_p0 z hz m]
  have hpderiv3_mul : ∀ {f g : Vec3 → ℝ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      ∀ c : Fin 3, pderiv3 c (fun w => f w * g w) z = pderiv3 c f z * g z + f z * pderiv3 c g z := by
    intro f g hf hg c
    unfold pderiv3
    have hm := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
    rw [hm.fderiv]; simp [smul_eq_mul]; ring
  have hpderiv3_sum : ∀ (s : Fin 3 → Vec3 → ℝ), (∀ i, DifferentiableAt ℝ (s i) z) →
      ∀ c : Fin 3, pderiv3 c (fun w => ∑ i : Fin 3, s i w) z = ∑ i : Fin 3, pderiv3 c (s i) z := by
    intro s hs c
    unfold pderiv3
    have hm : HasFDerivAt (fun w => ∑ i : Fin 3, s i w) (∑ i : Fin 3, fderiv ℝ (s i) z) z :=
      HasFDerivAt.fun_sum fun i _ => (hs i).hasFDerivAt
    rw [hm.fderiv]; simp [_root_.sum_apply]
  refine ⟨fun a b => ?_, ?_⟩
  · have hfn : (fun w => pullbackMetric3 h Ψ w a b) =
        fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i a *
          (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b) := by
      ext w; unfold pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    have hinner_d : ∀ i : Fin 3,
        DifferentiableAt ℝ (fun w => ∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b) z :=
      fun i => DifferentiableAt.fun_sum fun j _ => (hh_comp_d i j).fun_mul (hJ_d j b)
    rw [hpderiv3_sum (fun i w => jacMatrix3 Ψ w i a *
      (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b))
      (fun i => (hJ_d i a).fun_mul (hinner_d i))]
    have hstep : ∀ i : Fin 3,
        pderiv3 0 (fun w => jacMatrix3 Ψ w i a *
          (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b)) z =
          (∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z)) *
            (∑ j : Fin 3, h (Ψ z) i j * jacMatrix3 Ψ z j b) +
          jacMatrix3 Ψ z i a * ∑ j : Fin 3,
            ((∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z)) * jacMatrix3 Ψ z j b +
             h (Ψ z) i j * (∑ l : Fin 3, jacMatrix3 Ψ z l b * pderiv3 l (fun q => Z₃ q j) (Ψ z))) := by
      intro i
      rw [hpderiv3_mul (hJ_d i a) (hinner_d i) 0, hJ0_deriv a i,
        hpderiv3_sum (fun j w => h (Ψ w) i j * jacMatrix3 Ψ w j b)
          (fun j => (hh_comp_d i j).fun_mul (hJ_d j b))]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpderiv3_mul (hh_comp_d i j) (hJ_d j b) 0, hh_p0 i j, hJ0_deriv b j]
    simp_rw [hstep]
    have hreord :
        (∑ i : Fin 3,
          ((∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z)) *
            (∑ j : Fin 3, h (Ψ z) i j * jacMatrix3 Ψ z j b) +
           jacMatrix3 Ψ z i a * ∑ j : Fin 3,
            ((∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z)) * jacMatrix3 Ψ z j b +
             h (Ψ z) i j *
               (∑ l : Fin 3, jacMatrix3 Ψ z l b * pderiv3 l (fun q => Z₃ q j) (Ψ z))))) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          jacMatrix3 Ψ z k a * jacMatrix3 Ψ z l b * lieDerivMetric3 Z₃ h (Ψ z) k l := by
      unfold lieDerivMetric3
      simp only [Fin.sum_univ_three]; ring
    rw [hreord]
    simp [hZ_kill (Ψ z) hq]
  · let ζ : Vec3 → Fin 3 → ℝ := fun q i => covectorLower3 h Z₃ q i
    have hζ_dq : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => ζ q i) (Ψ z) := by
      intro i; dsimp [ζ]; unfold covectorLower3
      exact DifferentiableAt.fun_sum fun j _ => (hh_dq i j).mul (hZ_dq j)
    have hζ_comp_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => ζ (Ψ w) i) z :=
      fun i => (hζ_dq i).comp z (differentiableAt_pi.mpr hΨ_dz)
    have hpb_c0 : ∀ c : Fin 3,
        (fun w => pullbackMetric3 h Ψ w c 0) =ᶠ[𝓝 z]
          fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i c * ζ (Ψ w) i := by
      intro c
      filter_upwards [hU_z.mem_nhds hz] with w hw
      dsimp [ζ]
      unfold pullbackMetric3 covectorLower3
      have hp0 : ∀ j : Fin 3, jacMatrix3 Ψ w j 0 = Z₃ (Ψ w) j :=
        fun j => hΨ_p0 w hw j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
    have hp1_20 :
        pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z =
          ∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
            jacMatrix3 Ψ z i 2 * ∑ j : Fin 3, jacMatrix3 Ψ z j 1 * pderiv3 j (fun q => ζ q i) (Ψ z)) := by
      have hev := hpb_c0 2
      have h1 : pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z =
          pderiv3 1 (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 2 * ζ (Ψ w) i) z := by
        change fderiv ℝ (fun w => pullbackMetric3 h Ψ w 2 0) z (basisVec3 1) =
          fderiv ℝ (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 2 * ζ (Ψ w) i) z (basisVec3 1)
        rw [hev.fderiv_eq]
      rw [h1, hpderiv3_sum (fun i w => jacMatrix3 Ψ w i 2 * ζ (Ψ w) i)
        (fun i => (hJ_d i 2).fun_mul (hζ_comp_d i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpderiv3_mul (hJ_d i 2) (hζ_comp_d i) 1, pderiv3_comp_vec3 (hζ_dq i) hΨ_dz 1]
      rfl
    have hp2_10 :
        pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
          ∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
            jacMatrix3 Ψ z i 1 * ∑ j : Fin 3, jacMatrix3 Ψ z j 2 * pderiv3 j (fun q => ζ q i) (Ψ z)) := by
      have hev := hpb_c0 1
      have h1 : pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
          pderiv3 2 (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 1 * ζ (Ψ w) i) z := by
        change fderiv ℝ (fun w => pullbackMetric3 h Ψ w 1 0) z (basisVec3 2) =
          fderiv ℝ (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 1 * ζ (Ψ w) i) z (basisVec3 2)
        rw [hev.fderiv_eq]
      rw [h1, hpderiv3_sum (fun i w => jacMatrix3 Ψ w i 1 * ζ (Ψ w) i)
        (fun i => (hJ_d i 1).fun_mul (hζ_comp_d i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpderiv3_mul (hJ_d i 1) (hζ_comp_d i) 2, pderiv3_comp_vec3 (hζ_dq i) hΨ_dz 2]
      have hcomm : pderiv3 2 (fun w => jacMatrix3 Ψ w i 1) z =
          pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z := by
        change pderiv3 2 (pderiv3 1 (fun w => Ψ w i)) z = _
        exact (pderiv3_comm 1 2 (hΨ_cd2 i)).symm
      rw [hcomm]
    rw [hp1_20, hp2_10]
    have hdiff_curl :
        (∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
          jacMatrix3 Ψ z i 2 * ∑ j : Fin 3, jacMatrix3 Ψ z j 1 * pderiv3 j (fun q => ζ q i) (Ψ z))) -
        (∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
          jacMatrix3 Ψ z i 1 * ∑ j : Fin 3, jacMatrix3 Ψ z j 2 * pderiv3 j (fun q => ζ q i) (Ψ z))) =
        ∑ j : Fin 3, ∑ i : Fin 3,
          jacMatrix3 Ψ z j 1 * jacMatrix3 Ψ z i 2 *
            (pderiv3 j (fun q => ζ q i) (Ψ z) - pderiv3 i (fun q => ζ q j) (Ψ z)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hdiff_curl]
    have hcurl_sub : ∀ j i : Fin 3,
        pderiv3 j (fun q => ζ q i) (Ψ z) - pderiv3 i (fun q => ζ q j) (Ψ z) =
          2 * ((pderiv3 j ρ (Ψ z) / ρ (Ψ z)) * ζ (Ψ z) i -
               (pderiv3 i ρ (Ψ z) / ρ (Ψ z)) * ζ (Ψ z) j) :=
      fun j i => hK_curl (Ψ z) hq j i
    simp_rw [hcurl_sub]
    have hρ_comp_d : DifferentiableAt ℝ (fun w => ρ (Ψ w)) z :=
      hρ_dq.comp z (differentiableAt_pi.mpr hΨ_dz)
    have hρ2_p : ∀ c : Fin 3,
        pderiv3 c (fun w => (ρ (Ψ w)) ^ 2) z =
          2 * ρ (Ψ z) * ∑ j : Fin 3, jacMatrix3 Ψ z j c * pderiv3 j ρ (Ψ z) := by
      intro c
      have hsq : (fun w => (ρ (Ψ w)) ^ 2) = fun w => ρ (Ψ w) * ρ (Ψ w) := by ext w; ring
      rw [hsq, hpderiv3_mul hρ_comp_d hρ_comp_d c, pderiv3_comp_vec3 hρ_dq hΨ_dz c]
      ring
    have hpb20 : pullbackMetric3 h Ψ z 2 0 = ∑ i : Fin 3, jacMatrix3 Ψ z i 2 * ζ (Ψ z) i :=
      (hpb_c0 2).self_of_nhds
    have hpb10 : pullbackMetric3 h Ψ z 1 0 = ∑ i : Fin 3, jacMatrix3 Ψ z i 1 * ζ (Ψ z) i :=
      (hpb_c0 1).self_of_nhds
    rw [hρ2_p 1, hρ2_p 2, hpb20, hpb10]
    have hρ_ne : ρ (Ψ z) ≠ 0 := ne_of_gt (hρ_pos (Ψ z) hq)
    simp only [Fin.sum_univ_three]
    field_simp [hρ_ne]
    ring

set_option maxHeartbeats 1600000 in
/-- Short `q_opt`-geodesic convexity of `C = {p | v_S (p 0) ≤ p 1}` inside an optical flow chart
`(Ψ_flow, ρ_sq, β_fl, q_opt)` (Step 8 of Radu Lemma 4.6). -/
private lemma optical_flow_chart_short_geod_convexity4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {δ_ϕ r_y r_s : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ) (hr_y_pos : 0 < r_y) (hr_s_pos : 0 < r_s)
    {Ψ_flow : Vec3 → Vec3} {v_S : ℝ → ℝ}
    {ρ_sq : Vec2 → ℝ} {β_fl : Fin 2 → Vec2 → ℝ} {q_opt : Sym2Field2}
    (hBz_erg : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      Ψ_flow z ∈ S.openErgoregion3)
    (hΨ_cd_Bz : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i)
      {w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s})
    (hdet_Bz : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      IsUnit (jacMatrix3 Ψ_flow z).det)
    (hv_S_cont : ContinuousOn v_S (Ioo (-r_y) r_y))
    (hBz_under : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      z 2 < v_S (z 1) → Ψ_flow z ∈ extDomain3 S P H)
    (hBz_graph : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H)
    (hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hρ_sq_pos : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), 0 < ρ_sq p)
    (hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_symm : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), IsUnit (q_opt p).det)
    (hq_opt_posDef : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}),
      ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u)
    (hmetric_chr_beta_on_le :
      ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
        z 2 ≤ v_S (z 1) →
          pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
            opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
          (∀ k a b : Fin 3,
            christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
              christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
          pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) :
    ∃ r_conv : ℝ,
      0 < r_conv ∧ r_conv < r_y ∧ r_conv < r_s ∧
      euclidClosedBall2 0 r_conv ⊆ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s} ∧
      ∀ (c vc ac : ℝ → Vec2),
        ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => c r a) (vc u a) u) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => vc r a) (ac u a) u) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
          ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
            christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv) →
        v_S (c 0 0) ≤ c 0 1 →
        v_S (c 1 0) ≤ c 1 1 →
        ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1 := by
  let h : Sym2Field3 := quotientMetric3 S
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  let h_fl : Sym2Field3 := pullbackMetric3 h Ψ_flow
  let h_opt3 : Sym2Field3 := opticalWarpedMetric3 ρ_sq β_fl q_opt
  -- Step 8: Uniform optical-to-4D horizontal lift bounds and short `q_opt`-geodesic convexity
  let r_p0 : ℝ := min (r_y / 2) (r_s / 2)
  have hr_p0_pos : 0 < r_p0 := lt_min (half_pos hr_y_pos) (half_pos hr_s_pos)
  let K_p0 : Set Vec2 := euclidClosedBall2 0 r_p0
  have hK_p0_cpt : IsCompact K_p0 := isCompact_euclidClosedBall2 0 r_p0
  have h0_Kp0 : (0 : Vec2) ∈ K_p0 := by
    show euclidSqFin 2 ((0 : Vec2) - 0) ≤ r_p0 ^ 2
    rw [sub_zero, euclidSq2_zero]; positivity
  have hKp0_sub_U₂ : K_p0 ⊆ U₂ := by
    intro p hp
    have hsq : euclidSqFin 2 p ≤ r_p0 ^ 2 := by simpa [K_p0, euclidClosedBall2] using hp
    have h0_le : |p 0| ≤ r_p0 := by
      have h1 : (p 0) ^ 2 ≤ r_p0 ^ 2 := by
        refine le_trans ?_ hsq
        unfold euclidSqFin; simp [Fin.sum_univ_two, sq_nonneg]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_p0_pos)] at h2
    have h1_le : |p 1| ≤ r_p0 := by
      have h1 : (p 1) ^ 2 ≤ r_p0 ^ 2 := by
        refine le_trans ?_ hsq
        unfold euclidSqFin; simp [Fin.sum_univ_two, sq_nonneg]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_p0_pos)] at h2
    have hr0_y : r_p0 ≤ r_y / 2 := min_le_left _ _
    have hr0_s : r_p0 ≤ r_s / 2 := min_le_right _ _
    exact ⟨abs_lt.mp (by linarith [hr_y_pos]), abs_lt.mp (by linarith [hr_s_pos])⟩
  let f_qβ : Vec2 → ℝ := fun p =>
    Real.sqrt (|q_opt p 0 0| + 2 * |q_opt p 0 1| + |q_opt p 1 1|) +
      |β_fl 0 p| + |β_fl 1 p| + 1
  have hf_qβ_cont : ContinuousOn f_qβ K_p0 := by
    have hq00 : ContinuousOn (fun p => |q_opt p 0 0|) K_p0 :=
      continuous_abs.comp_continuousOn ((hq_opt_cd 0 0).continuousOn.mono hKp0_sub_U₂)
    have hq01 : ContinuousOn (fun p => 2 * |q_opt p 0 1|) K_p0 :=
      continuousOn_const.mul
        (continuous_abs.comp_continuousOn ((hq_opt_cd 0 1).continuousOn.mono hKp0_sub_U₂))
    have hq11 : ContinuousOn (fun p => |q_opt p 1 1|) K_p0 :=
      continuous_abs.comp_continuousOn ((hq_opt_cd 1 1).continuousOn.mono hKp0_sub_U₂)
    have hb0 : ContinuousOn (fun p => |β_fl 0 p|) K_p0 :=
      continuous_abs.comp_continuousOn ((hβ_fl_cd 0).continuousOn.mono hKp0_sub_U₂)
    have hb1 : ContinuousOn (fun p => |β_fl 1 p|) K_p0 :=
      continuous_abs.comp_continuousOn ((hβ_fl_cd 1).continuousOn.mono hKp0_sub_U₂)
    exact (((Real.continuous_sqrt.comp_continuousOn ((hq00.add hq01).add hq11)).add hb0).add hb1).add
      continuousOn_const
  obtain ⟨p_qβ, hp_qβ_K, hp_qβ_max⟩ := hK_p0_cpt.exists_isMaxOn ⟨0, h0_Kp0⟩ hf_qβ_cont
  let M_qβ : ℝ := f_qβ p_qβ
  have hM_qβ_ge : 1 ≤ M_qβ := by
    dsimp [M_qβ, f_qβ]
    have h1 := Real.sqrt_nonneg (|q_opt p_qβ 0 0| + 2 * |q_opt p_qβ 0 1| + |q_opt p_qβ 1 1|)
    have h2 := abs_nonneg (β_fl 0 p_qβ)
    have h3 := abs_nonneg (β_fl 1 p_qβ)
    linarith
  let mkZ3 : ℝ × Vec2 → Vec3 := fun p => ![p.1, p.2 0, p.2 1]
  have hmkZ3_cont : Continuous mkZ3 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
  let K_z0 : Set Vec3 := mkZ3 '' (Icc (-δ_ϕ / 2) (δ_ϕ / 2) ×ˢ K_p0)
  have hK_z0_cpt : IsCompact K_z0 :=
    (isCompact_Icc.prod hK_p0_cpt).image hmkZ3_cont
  have h0_Kz0 : (0 : Vec3) ∈ K_z0 := by
    refine ⟨(0, 0), ⟨⟨by linarith [hδ_ϕ_pos], by linarith [hδ_ϕ_pos]⟩, h0_Kp0⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  have hKz0_sub_Bz : K_z0 ⊆ B_z := by
    intro _ hz
    rcases hz with ⟨p_z, hmem, rfl⟩
    have hϕ₀ : p_z.1 ∈ Icc (-δ_ϕ / 2) (δ_ϕ / 2) := hmem.1
    have hpU : p_z.2 ∈ U₂ := hKp0_sub_U₂ hmem.2
    refine ⟨⟨?_, ?_⟩, hpU.1, hpU.2⟩
    · change -δ_ϕ < p_z.1; linarith only [hϕ₀.1, hδ_ϕ_pos]
    · change p_z.1 < δ_ϕ; linarith only [hϕ₀.2, hδ_ϕ_pos]
  let f_J : Vec3 → ℝ := fun z =>
    (∑ i : Fin 3, ∑ j : Fin 3, |jacMatrix3 Ψ_flow z i j|) + 1
  have hf_J_cont : ContinuousOn f_J K_z0 :=
    (continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        continuous_abs.comp_continuousOn
          ((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz i j).continuousOn.mono hKz0_sub_Bz)).add
      continuousOn_const
  obtain ⟨z_J, hz_J_K, hz_J_max⟩ := hK_z0_cpt.exists_isMaxOn ⟨0, h0_Kz0⟩ hf_J_cont
  let M_J : ℝ := f_J z_J
  have hM_J_ge : 1 ≤ M_J := by
    dsimp [M_J, f_J]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |jacMatrix3 Ψ_flow z_J i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let f_g0 : Vec3 → ℝ := fun z =>
    (∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z)) 0 i.succ|) /
      S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0 + 1
  have hΨ_pt_cont : ContinuousOn (fun z => spacetimePoint4 0 (Ψ_flow z)) K_z0 :=
    contDiff_spacetimePoint4.continuous.comp_continuousOn
      (continuousOn_const.prodMk ((contDiffOn_pi.mpr hΨ_cd_Bz).continuousOn.mono hKz0_sub_Bz))
  have hKz0_pt_Ω : MapsTo (fun z => spacetimePoint4 0 (Ψ_flow z)) K_z0 (stationaryCylinder4 S.Ω₃) :=
    fun z hz => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
      (S.Q_sub_Ω₃ (hBz_erg _ (hKz0_sub_Bz hz)).1)
  have hg00_pos_Bz : ∀ z ∈ B_z, 0 < S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0 := by
    intro z hz
    have hpos := (hBz_erg z hz).2
    rwa [S.killingNorm_stationary_eq_g00] at hpos
  have hf_g0_cont : ContinuousOn f_g0 K_z0 := by
    have hnum : ContinuousOn
        (fun z => ∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z)) 0 i.succ|) K_z0 :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        continuous_abs.comp_continuousOn
          ((S.vacuum.smooth 0 i.succ).continuousOn.comp hΨ_pt_cont hKz0_pt_Ω)
    have hden : ContinuousOn (fun z => S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0) K_z0 :=
      (S.vacuum.smooth 0 0).continuousOn.comp hΨ_pt_cont hKz0_pt_Ω
    exact (hnum.div hden fun z hz => ne_of_gt (hg00_pos_Bz z (hKz0_sub_Bz hz))).add continuousOn_const
  obtain ⟨z_g0, hz_g0_K, hz_g0_max⟩ := hK_z0_cpt.exists_isMaxOn ⟨0, h0_Kz0⟩ hf_g0_cont
  let M_g0 : ℝ := f_g0 z_g0
  have hM_g0_ge : 1 ≤ M_g0 := by
    dsimp [M_g0, f_g0]
    have : 0 ≤ (∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z_g0)) 0 i.succ|) /
        S.g (spacetimePoint4 0 (Ψ_flow z_g0)) 0 0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (le_of_lt (hg00_pos_Bz z_g0 (hKz0_sub_Bz hz_g0_K)))
    linarith
  let K_vel : ℝ := 24 * M_g0 * M_J * M_qβ
  have hK_vel_pos : 0 < K_vel := by
    have hm1 : 0 < M_g0 := by linarith only [hM_g0_ge]
    have hm2 : 0 < M_J := by linarith only [hM_J_ge]
    have hm3 : 0 < M_qβ := by linarith only [hM_qβ_ge]
    dsimp [K_vel]; positivity
  let r_conv : ℝ := min (min (r_p0 / 2) (δ_ϕ / (32 * M_qβ))) (ε₀ / (2 * K_vel))
  have hr_conv_pos : 0 < r_conv :=
    lt_min
      (lt_min (half_pos hr_p0_pos) (div_pos hδ_ϕ_pos (by linarith [hM_qβ_ge])))
      (div_pos hε₀ (by linarith [hK_vel_pos]))
  have hr_conv_lt_ry : r_conv < r_y := by
    have h1 : r_conv ≤ r_p0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : r_p0 ≤ r_y / 2 := min_le_left _ _
    linarith [hr_y_pos]
  have hr_conv_lt_rs : r_conv < r_s := by
    have h1 : r_conv ≤ r_p0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : r_p0 ≤ r_s / 2 := min_le_right _ _
    linarith [hr_s_pos]
  have hr_conv_sub_Kp0 : euclidClosedBall2 0 r_conv ⊆ K_p0 := by
    intro p hp
    show euclidSqFin 2 (p - 0) ≤ r_p0 ^ 2
    have h1 : euclidSqFin 2 (p - 0) ≤ r_conv ^ 2 := hp
    have h2 : r_conv ≤ r_p0 :=
      le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith only [hr_p0_pos])
    have h3 : r_conv ^ 2 ≤ r_p0 ^ 2 := by
      rw [sq, sq]; exact mul_le_mul h2 h2 (le_of_lt hr_conv_pos) (le_of_lt hr_p0_pos)
    exact le_trans h1 h3
  have hr_conv_sub_U₂ : euclidClosedBall2 0 r_conv ⊆ U₂ :=
    hr_conv_sub_Kp0.trans hKp0_sub_U₂
  have hconv_geod : ∀ (c vc ac : ℝ → Vec2),
      ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => c r a) (vc u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => vc r a) (ac u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
        ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
          christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv) →
      v_S (c 0 0) ≤ c 0 1 →
      v_S (c 1 0) ≤ c 1 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1 := by
    intro c vc ac hc_cd hc_in hc_hd hvc_hd hc_geod hvc_bd hc0 hc1
    by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀_Icc, hu₀_lt⟩ := hnot
    let I_dom : Set ℝ := Ioo (-1 / 4 : ℝ) (5 / 4)
    have hIcc_sub_dom : Icc (0 : ℝ) 1 ⊆ I_dom :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc_Kp0 : ∀ u ∈ I_dom, c u ∈ K_p0 := fun u hu =>
      hr_conv_sub_Kp0 (le_of_lt (hc_in u hu).2)
    have hc_U₂ : ∀ u ∈ I_dom, c u ∈ U₂ := fun u hu => hKp0_sub_U₂ (hc_Kp0 u hu)
    have hvc_cd : ContDiffOn ℝ (⊤ : ℕ∞) vc I_dom := by
      rw [contDiffOn_pi]
      intro a u hu
      have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c r a) u :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).contDiff.comp_contDiffOn
          hc_cd).contDiffAt (isOpen_Ioo.mem_nhds hu))
      have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => fderiv ℝ (fun s => c s a) r 1) u :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp u
          (hca.fderiv_right (by simp))
      have hev : (fun r => vc r a) =ᶠ[𝓝 u] fun r => fderiv ℝ (fun s => c s a) r 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
        have h1 := (hc_hd r hr a).hasFDerivAt.fderiv
        rw [h1]; simp
      exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt
    -- `q_opt`-speed conservation along `(c, vc)`
    let f_spd : ℝ → ℝ := fun u => quadForm2 (q_opt (c u)) (vc u)
    have hf_spd_hd : ∀ u ∈ I_dom, HasDerivAt f_spd 0 u := by
      intro u hu
      have hcu_U₂ : c u ∈ U₂ := hc_U₂ u hu
      have hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q_opt p a b) (c u) := fun a b =>
        (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hcu_U₂)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hqc_hd : ∀ a b : Fin 2,
          HasDerivAt (fun r => q_opt (c r) a b)
            (∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) u := by
        intro a b
        have hc_vec : HasDerivAt c (vc u) u := by
          have heq : c = fun r => (c r 0) • (![1, 0] : Vec2) + (c r 1) • (![0, 1] : Vec2) := by
            ext r i; fin_cases i <;> simp
          have hveq : vc u = (vc u 0) • (![1, 0] : Vec2) + (vc u 1) • (![0, 1] : Vec2) := by
            ext i; fin_cases i <;> simp
          rw [heq, hveq]
          exact ((hc_hd u hu 0).smul_const _).add ((hc_hd u hu 1).smul_const _)
        have hcomp := (hq_d a b).hasFDerivAt.comp_hasDerivAt u hc_vec
        have hval : fderiv ℝ (fun p => q_opt p a b) (c u) (vc u) =
            ∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u) := by
          have hveq : vc u = (vc u 0) • basisVec2 0 + (vc u 1) • basisVec2 1 := by
            ext i; fin_cases i <;> simp [basisVec2]
          conv_lhs => rw [hveq]
          simp [map_add, map_smul, pderiv2, Fin.sum_univ_two, smul_eq_mul]
        rwa [hval] at hcomp
      have hsum_hd : HasDerivAt
          (fun r => ∑ a : Fin 2, ∑ b : Fin 2, (q_opt (c r) a b * vc r a) * vc r b)
          (∑ a : Fin 2, ∑ b : Fin 2,
            (((∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) * vc u a +
              q_opt (c u) a b * ac u a) * vc u b +
             (q_opt (c u) a b * vc u a) * ac u b)) u :=
        HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
          (((hqc_hd a b).mul (hvc_hd u hu a)).mul (hvc_hd u hu b))
      have hq_mul_Γ : ∀ d : Fin 2,
          ∑ e : Fin 2, q_opt (c u) d e * (-ac u e) =
            (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
              (pderiv2 a (fun p => q_opt p b d) (c u) +
               pderiv2 b (fun p => q_opt p a d) (c u) -
               pderiv2 d (fun p => q_opt p a b) (c u)) * vc u a * vc u b := by
        intro d
        have hneg_ac : ∀ e : Fin 2, -ac u e =
            ∑ a : Fin 2, ∑ b : Fin 2, christoffel2 q_opt (c u) e a b * vc u a * vc u b :=
          fun e => by linarith [hc_geod u hu e]
        simp_rw [hneg_ac]
        have hmul2 : q_opt (c u) * (q_opt (c u))⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (q_opt (c u)) (hq_opt_det (c u) hcu_U₂)
        have hkr : ∀ m : Fin 2,
            ∑ e : Fin 2, q_opt (c u) d e * (q_opt (c u))⁻¹ e m = if d = m then 1 else 0 := by
          intro m
          have := congr_fun (congr_fun hmul2 d) m
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        unfold christoffel2
        have hrew :
            (∑ e : Fin 2, q_opt (c u) d e *
              ∑ a : Fin 2, ∑ b : Fin 2,
                ((1 / 2 : ℝ) * ∑ m : Fin 2, (q_opt (c u))⁻¹ e m *
                  (pderiv2 a (fun p => q_opt p b m) (c u) +
                   pderiv2 b (fun p => q_opt p a m) (c u) -
                   pderiv2 m (fun p => q_opt p a b) (c u))) * vc u a * vc u b) =
            (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
              (∑ m : Fin 2, (∑ e : Fin 2, q_opt (c u) d e * (q_opt (c u))⁻¹ e m) *
                (pderiv2 a (fun p => q_opt p b m) (c u) +
                 pderiv2 b (fun p => q_opt p a m) (c u) -
                 pderiv2 m (fun p => q_opt p a b) (c u))) * vc u a * vc u b := by
          simp only [Fin.sum_univ_two]; ring
        rw [hrew]; simp_rw [hkr]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsym_u := hq_opt_symm (c u) hcu_U₂
      have hq10 : q_opt (c u) 1 0 = q_opt (c u) 0 1 := by
        have := congr_fun (congr_fun hsym_u 0) 1; simpa [Matrix.transpose_apply] using this
      have hp_q10 : ∀ e : Fin 2,
          pderiv2 e (fun p => q_opt p 1 0) (c u) = pderiv2 e (fun p => q_opt p 0 1) (c u) := by
        intro e
        have hev : (fun p => q_opt p 1 0) =ᶠ[𝓝 (c u)] (fun p => q_opt p 0 1) := by
          filter_upwards [hU₂_open.mem_nhds hcu_U₂] with p hp
          have := congr_fun (congr_fun (hq_opt_symm p hp) 0) 1
          simpa [Matrix.transpose_apply] using this
        unfold pderiv2; rw [hev.fderiv_eq]
      have h0 := congr_arg (· * vc u 0) (hq_mul_Γ 0)
      have h1 := congr_arg (· * vc u 1) (hq_mul_Γ 1)
      simp only [Fin.sum_univ_two, hq10, hp_q10] at h0 h1
      have hzero :
          (∑ a : Fin 2, ∑ b : Fin 2,
            (((∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) * vc u a +
              q_opt (c u) a b * ac u a) * vc u b +
             (q_opt (c u) a b * vc u a) * ac u b)) = 0 := by
        simp only [Fin.sum_univ_two, hq10, hp_q10]
        linarith only [h0, h1]
      rw [hzero] at hsum_hd
      have hfn : f_spd = fun r => ∑ a : Fin 2, ∑ b : Fin 2, (q_opt (c r) a b * vc r a) * vc r b := by
        ext r; unfold f_spd quadForm2 bilinForm2; simp only [Fin.sum_univ_two]; ring
      rwa [hfn]
    have hf_spd_eq : ∀ u ∈ I_dom, f_spd u = f_spd 0 := by
      intro u hu
      have h0_dom : (0 : ℝ) ∈ I_dom := ⟨by norm_num, by norm_num⟩
      have hseg : uIcc 0 u ⊆ I_dom :=
        (convex_Ioo (-1 / 4 : ℝ) (5 / 4)).ordConnected.uIcc_subset h0_dom hu
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f_spd) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun r hr => (hf_spd_hd r (hseg hr)).hasDerivWithinAt)
        (fun _ _ => by simp) (convex_uIcc 0 u) right_mem_uIcc left_mem_uIcc
      simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
      exact hmvt.symm
    have hvc0_ne : vc 0 ≠ 0 := by
      intro h0
      have hf0 : f_spd 0 = 0 := by
        dsimp [f_spd]; rw [h0]; unfold quadForm2 bilinForm2; simp
      have hvc_zero : ∀ u ∈ Icc (0 : ℝ) 1, vc u = 0 := by
        intro u hu
        by_contra hne
        have hpos := hq_opt_posDef (c u) (hc_U₂ u (hIcc_sub_dom hu)) (vc u) hne
        have heq := hf_spd_eq u (hIcc_sub_dom hu)
        dsimp [f_spd] at heq hf0; linarith
      have hc_eq : ∀ a : Fin 2, c u₀ a = c 0 a := by
        intro a
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => c r a) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun r hr => by
            have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hu₀_Icc.2⟩
            have hd := hc_hd r (hIcc_sub_dom hr_Icc) a
            rw [hvc_zero r hr_Icc] at hd
            exact hd.hasDerivWithinAt)
          (fun _ _ => by simp) (convex_Icc 0 u₀) ⟨le_refl 0, hu₀_Icc.1⟩ ⟨hu₀_Icc.1, le_refl u₀⟩
        simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
        exact hmvt
      have hc_u0_0 : c u₀ = c 0 := by ext a; exact hc_eq a
      rw [hc_u0_0] at hu₀_lt
      linarith [hc0]
    have hvc_ne : ∀ u ∈ I_dom, vc u ≠ 0 := by
      intro u hu h0
      have hfu : f_spd u = 0 := by
        dsimp [f_spd]; rw [h0]; unfold quadForm2 bilinForm2; simp
      have hpos := hq_opt_posDef (c 0) (hc_U₂ 0 ⟨by norm_num, by norm_num⟩) (vc 0) hvc0_ne
      have heq := hf_spd_eq u hu
      dsimp [f_spd] at heq hfu; linarith
    let k : ℝ := Real.sqrt (f_spd 0)
    have hk_sq : ∀ u ∈ I_dom, k ^ 2 = quadForm2 (q_opt (c u)) (vc u) := by
      intro u hu
      have hpos := hq_opt_posDef (c 0) (hc_U₂ 0 ⟨by norm_num, by norm_num⟩) (vc 0) hvc0_ne
      dsimp [k]; rw [Real.sq_sqrt (le_of_lt hpos)]
      exact (hf_spd_eq u hu).symm
    -- Excursion subinterval `(u₁, u₂) ⊆ (0, 1)` around `u₀`
    let g_exc : ℝ → ℝ := fun u => c u 1 - v_S (c u 0)
    have hc_cont_Icc : ContinuousOn c (Icc (0 : ℝ) 1) := hc_cd.continuousOn.mono hIcc_sub_dom
    have hg_exc_cont : ContinuousOn g_exc (Icc (0 : ℝ) 1) := by
      have hc0_cont : ContinuousOn (fun u => c u 0) (Icc (0 : ℝ) 1) :=
        (continuous_apply 0).comp_continuousOn hc_cont_Icc
      have hc1_cont : ContinuousOn (fun u => c u 1) (Icc (0 : ℝ) 1) :=
        (continuous_apply 1).comp_continuousOn hc_cont_Icc
      exact hc1_cont.sub (hv_S_cont.comp hc0_cont fun u hu => (hc_U₂ u (hIcc_sub_dom hu)).1)
    have hg_u0_neg : g_exc u₀ < 0 := by dsimp [g_exc]; linarith [hu₀_lt]
    let F_left : Set ℝ := {u ∈ Icc 0 u₀ | 0 ≤ g_exc u}
    have hFl_closed : IsClosed F_left :=
      (hg_exc_cont.mono fun u hu => ⟨hu.1, le_trans hu.2 hu₀_Icc.2⟩).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hFl_ne : F_left.Nonempty :=
      ⟨0, ⟨le_refl 0, hu₀_Icc.1⟩, by dsimp [g_exc]; linarith [hc0]⟩
    have hFl_bdd : BddAbove F_left := ⟨u₀, fun _ hu => hu.1.2⟩
    let u₁ : ℝ := sSup F_left
    have hu₁_mem : u₁ ∈ F_left := hFl_closed.csSup_mem hFl_ne hFl_bdd
    have hu₁_lt_u0 : u₁ < u₀ := by
      refine lt_of_le_of_ne hu₁_mem.1.2 fun h => ?_
      have := hu₁_mem.2; rw [h] at this; linarith [hg_u0_neg]
    have hg_lt_left : ∀ u ∈ Ioo u₁ u₀, g_exc u < 0 := by
      intro u hu
      by_contra hge; push Not at hge
      have hle := le_csSup hFl_bdd ⟨⟨le_trans hu₁_mem.1.1 (le_of_lt hu.1), le_of_lt hu.2⟩, hge⟩
      linarith [hu.1, hle]
    have hg_u1_zero : g_exc u₁ = 0 := by
      refine le_antisymm ?_ hu₁_mem.2
      let s_l : ℕ → ℝ := fun n => u₁ + (u₀ - u₁) / ((n : ℝ) + 2)
      have hs_in : ∀ n : ℕ, s_l n ∈ Ioo u₁ u₀ ∧ s_l n ∈ Icc (0 : ℝ) 1 := by
        intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1_lt : (1 : ℝ) < (n : ℝ) + 2 := by
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [hnn]
        have hfp : 0 < (u₀ - u₁) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu₁_lt_u0) hden
        have hfl : (u₀ - u₁) / ((n : ℝ) + 2) < u₀ - u₁ :=
          div_lt_self (sub_pos.mpr hu₁_lt_u0) h1_lt
        exact ⟨⟨by dsimp [s_l]; linarith only [hfp], by dsimp [s_l]; linarith only [hfl]⟩,
               ⟨by dsimp [s_l]; linarith only [hfp, hu₁_mem.1.1],
                by dsimp [s_l]; linarith only [hfl, hu₀_Icc.2]⟩⟩
      have hs_tend : Tendsto s_l atTop (𝓝 u₁) := by
        have hd : Tendsto (fun n : ℕ => (u₀ - u₁) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := u₀ - u₁)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_l] using (tendsto_const_nhds (x := u₁)).add hd
      have hu₁_Icc : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁_mem.1.1, le_trans hu₁_mem.1.2 hu₀_Icc.2⟩
      have hgt : Tendsto (g_exc ∘ s_l) atTop (𝓝 (g_exc u₁)) :=
        (hg_exc_cont.continuousWithinAt hu₁_Icc).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs_tend, Eventually.of_forall fun n => (hs_in n).2⟩)
      exact le_of_tendsto hgt (Eventually.of_forall fun n => le_of_lt (hg_lt_left _ (hs_in n).1))
    let F_right : Set ℝ := {u ∈ Icc u₀ 1 | 0 ≤ g_exc u}
    have hFr_closed : IsClosed F_right :=
      (hg_exc_cont.mono fun u hu => ⟨le_trans hu₀_Icc.1 hu.1, hu.2⟩).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hFr_ne : F_right.Nonempty :=
      ⟨1, ⟨hu₀_Icc.2, le_refl 1⟩, by dsimp [g_exc]; linarith [hc1]⟩
    have hFr_bdd : BddBelow F_right := ⟨u₀, fun _ hu => hu.1.1⟩
    let u₂ : ℝ := sInf F_right
    have hu₂_mem : u₂ ∈ F_right := hFr_closed.csInf_mem hFr_ne hFr_bdd
    have hu0_lt_u2 : u₀ < u₂ := by
      refine lt_of_le_of_ne hu₂_mem.1.1 fun h => ?_
      have := hu₂_mem.2; rw [← h] at this; linarith [hg_u0_neg]
    have hg_lt_right : ∀ u ∈ Ioo u₀ u₂, g_exc u < 0 := by
      intro u hu
      by_contra hge; push Not at hge
      have hle := csInf_le hFr_bdd ⟨⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) hu₂_mem.1.2⟩, hge⟩
      linarith [hu.2, hle]
    have hg_u2_zero : g_exc u₂ = 0 := by
      refine le_antisymm ?_ hu₂_mem.2
      let s_r : ℕ → ℝ := fun n => u₂ - (u₂ - u₀) / ((n : ℝ) + 2)
      have hs_in : ∀ n : ℕ, s_r n ∈ Ioo u₀ u₂ ∧ s_r n ∈ Icc (0 : ℝ) 1 := by
        intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1_lt : (1 : ℝ) < (n : ℝ) + 2 := by
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [hnn]
        have hfp : 0 < (u₂ - u₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu0_lt_u2) hden
        have hfl : (u₂ - u₀) / ((n : ℝ) + 2) < u₂ - u₀ :=
          div_lt_self (sub_pos.mpr hu0_lt_u2) h1_lt
        exact ⟨⟨by dsimp [s_r]; linarith only [hfl], by dsimp [s_r]; linarith only [hfp]⟩,
               ⟨by dsimp [s_r]; linarith only [hfl, hu₀_Icc.1],
                by dsimp [s_r]; linarith only [hfp, hu₂_mem.1.2]⟩⟩
      have hs_tend : Tendsto s_r atTop (𝓝 u₂) := by
        have hd : Tendsto (fun n : ℕ => (u₂ - u₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := u₂ - u₀)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_r] using (tendsto_const_nhds (x := u₂)).sub hd
      have hu₂_Icc : u₂ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hu₀_Icc.1 hu₂_mem.1.1, hu₂_mem.1.2⟩
      have hgt : Tendsto (g_exc ∘ s_r) atTop (𝓝 (g_exc u₂)) :=
        (hg_exc_cont.continuousWithinAt hu₂_Icc).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs_tend, Eventually.of_forall fun n => (hs_in n).2⟩)
      exact le_of_tendsto hgt (Eventually.of_forall fun n => le_of_lt (hg_lt_right _ (hs_in n).1))
    have hg_lt_on_exc : ∀ u ∈ Ioo u₁ u₂, c u 1 < v_S (c u 0) := by
      intro u hu
      have hneg : g_exc u < 0 := by
        rcases lt_trichotomy u u₀ with hlt | rfl | hgt
        · exact hg_lt_left u ⟨hu.1, hlt⟩
        · exact hg_u0_neg
        · exact hg_lt_right u ⟨hgt, hu.2⟩
      dsimp [g_exc] at hneg; linarith
    -- Smooth phase lift `ϕ(t)` on `(-1/8, 9/8) ⊆ I_dom` via 1D smooth cutoff
    let g_ϕ : ℝ → ℝ := fun u => k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)
    have hg_ϕ_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_ϕ I_dom := by
      have hb0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => β_fl 0 (c u)) I_dom :=
        (hβ_fl_cd 0).comp hc_cd hc_U₂
      have hb1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => β_fl 1 (c u)) I_dom :=
        (hβ_fl_cd 1).comp hc_cd hc_U₂
      have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => vc u 0) I_dom :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn
          hvc_cd
      have hv1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => vc u 1) I_dom :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn
          hvc_cd
      exact contDiffOn_const.sub ((hb0.mul hv0).add (hb1.mul hv1))
    let U1_fin : Set (Fin 1 → ℝ) := {w | w 0 ∈ I_dom}
    let K1_fin : Set (Fin 1 → ℝ) := (fun r : ℝ => (fun _ : Fin 1 => r)) '' Icc (-1 / 8 : ℝ) (9 / 8)
    have hU1_open : IsOpen U1_fin := isOpen_Ioo.preimage (continuous_apply 0)
    have hK1_cpt : IsCompact K1_fin :=
      isCompact_Icc.image (continuous_pi fun _ => continuous_id)
    have hK1_U1 : K1_fin ⊆ U1_fin := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨W1_fin, K_supp_fin, χ_fin, hW1_fin_open, hKsupp_cpt, hK1_W1, hW1_Ksupp, hKsupp_U1,
      hχ_fin_cd, hχ_fin_one, hχ_fin_zero⟩ :=
      exists_smooth_compact_cutoff_fin hU1_open hK1_cpt hK1_U1
    let emb1 : ℝ → (Fin 1 → ℝ) := fun r _ => r
    have hemb1_cd : ContDiff ℝ (⊤ : ℕ∞) emb1 := contDiff_pi.mpr fun _ => contDiff_id
    let W₁_t : Set ℝ := emb1 ⁻¹' W1_fin
    let K_supp_t : Set ℝ := emb1 ⁻¹' K_supp_fin
    let χ₁ : ℝ → ℝ := fun r => χ_fin (emb1 r)
    have hKsupp_closed : IsClosed K_supp_t := hKsupp_cpt.isClosed.preimage hemb1_cd.continuous
    have hIcc_W₁ : Icc (-1 / 8 : ℝ) (9 / 8) ⊆ W₁_t := fun r hr => hK1_W1 ⟨r, hr, rfl⟩
    have hKsupp_Idom : K_supp_t ⊆ I_dom := fun r hr => hKsupp_U1 hr
    have hχ₁_cd : ContDiff ℝ (⊤ : ℕ∞) χ₁ := hχ_fin_cd.comp hemb1_cd
    have hχ₁_one : ∀ r ∈ W₁_t, χ₁ r = 1 := fun r hr => hχ_fin_one (emb1 r) hr
    have hχ₁_zero : ∀ r, r ∉ K_supp_t → χ₁ r = 0 := fun r hr => hχ_fin_zero (emb1 r) hr
    let g_ϕ_glob : ℝ → ℝ := fun r => χ₁ r * g_ϕ r
    have hg_ϕ_glob_cd : ContDiff ℝ (⊤ : ℕ∞) g_ϕ_glob := by
      rw [contDiff_iff_contDiffAt]
      intro r₀
      by_cases hr₀ : r₀ ∈ I_dom
      · exact hχ₁_cd.contDiffAt.mul (hg_ϕ_cd.contDiffAt (isOpen_Ioo.mem_nhds hr₀))
      · have hr₀_not : r₀ ∈ K_supp_tᶜ := fun h => hr₀ (hKsupp_Idom h)
        have hev : g_ϕ_glob =ᶠ[𝓝 r₀] fun _ => 0 := by
          filter_upwards [hKsupp_closed.isOpen_compl.mem_nhds hr₀_not] with r hr
          dsimp [g_ϕ_glob]; rw [hχ₁_zero r hr, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let ϕ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g_ϕ_glob r
    have hϕ_hd_glob : ∀ t : ℝ, HasDerivAt ϕ (g_ϕ_glob t) t :=
      fun t => (hg_ϕ_glob_cd.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hϕ_cd : ContDiff ℝ (⊤ : ℕ∞) ϕ := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨fun t => (hϕ_hd_glob t).differentiableAt, ?_⟩
      have hder : deriv ϕ = g_ϕ_glob := funext fun t => (hϕ_hd_glob t).deriv
      rwa [hder]
    have hϕ_0 : ϕ 0 = 0 := intervalIntegral.integral_same
    have hϕ_hd_on : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), HasDerivAt ϕ (g_ϕ t) t := by
      intro t ht
      have hd := hϕ_hd_glob t
      have heq : g_ϕ_glob t = g_ϕ t := by dsimp [g_ϕ_glob]; rw [hχ₁_one t (hIcc_W₁ ht), one_mul]
      rwa [heq] at hd
    -- Bounds on `k`, `g_ϕ`, `ϕ`, and the `3D`/`4D` lifted velocities
    have hk_bd : k ≤ 4 * M_qβ * r_conv := by
      have h0_dom : (0 : ℝ) ∈ I_dom := ⟨by norm_num, by norm_num⟩
      have hc0_K : c 0 ∈ K_p0 := hc_Kp0 0 h0_dom
      have hmax0 : f_qβ (c 0) ≤ M_qβ := hp_qβ_max hc0_K
      have hrt_le : Real.sqrt (|q_opt (c 0) 0 0| + 2 * |q_opt (c 0) 0 1| + |q_opt (c 0) 1 1|) ≤ M_qβ := by
        dsimp [f_qβ] at hmax0
        linarith [abs_nonneg (β_fl 0 (c 0)), abs_nonneg (β_fl 1 (c 0))]
      have hsum_nn : 0 ≤ |q_opt (c 0) 0 0| + 2 * |q_opt (c 0) 0 1| + |q_opt (c 0) 1 1| := by positivity
      have hsum_le : |q_opt (c 0) 0 0| + 2 * |q_opt (c 0) 0 1| + |q_opt (c 0) 1 1| ≤ M_qβ ^ 2 := by
        have h1 := mul_le_mul hrt_le hrt_le (Real.sqrt_nonneg _) (by linarith [hM_qβ_ge])
        rwa [← sq, Real.sq_sqrt hsum_nn, ← sq] at h1
      have hv0_le : |vc 0 0| ≤ euclidNorm2 (vc 0) ∧ |vc 0 1| ≤ euclidNorm2 (vc 0) := by
        constructor
        · simpa [Real.norm_eq_abs] using (norm_le_pi_norm (vc 0) 0).trans (norm_pi_le_euclidNorm2 _)
        · simpa [Real.norm_eq_abs] using (norm_le_pi_norm (vc 0) 1).trans (norm_pi_le_euclidNorm2 _)
      have hsym0 := hq_opt_symm (c 0) (hc_U₂ 0 h0_dom)
      have h10 : q_opt (c 0) 1 0 = q_opt (c 0) 0 1 := by
        have := congr_fun (congr_fun hsym0 0) 1; simpa [Matrix.transpose_apply] using this
      have hqf_le : f_spd 0 ≤ (M_qβ * (4 * r_conv)) ^ 2 := by
        have hqf_eq : f_spd 0 =
            q_opt (c 0) 0 0 * vc 0 0 * vc 0 0 +
              2 * (q_opt (c 0) 0 1 * vc 0 0 * vc 0 1) +
              q_opt (c 0) 1 1 * vc 0 1 * vc 0 1 := by
          dsimp [f_spd]; unfold quadForm2 bilinForm2
          simp only [Fin.sum_univ_two, h10]; ring
        rw [hqf_eq]
        have he1 : q_opt (c 0) 0 0 * vc 0 0 * vc 0 0 ≤ |q_opt (c 0) 0 0| * (euclidNorm2 (vc 0)) ^ 2 := by
          calc q_opt (c 0) 0 0 * vc 0 0 * vc 0 0
              ≤ |q_opt (c 0) 0 0 * vc 0 0 * vc 0 0| := le_abs_self _
            _ = |q_opt (c 0) 0 0| * (|vc 0 0| * |vc 0 0|) := by rw [abs_mul, abs_mul, mul_assoc]
            _ ≤ |q_opt (c 0) 0 0| * (euclidNorm2 (vc 0)) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [sq]; exact mul_le_mul hv0_le.1 hv0_le.1 (abs_nonneg _) (euclidNorm2_nonneg _)
        have he2 : 2 * (q_opt (c 0) 0 1 * vc 0 0 * vc 0 1) ≤
            2 * |q_opt (c 0) 0 1| * (euclidNorm2 (vc 0)) ^ 2 := by
          have hsub : q_opt (c 0) 0 1 * vc 0 0 * vc 0 1 ≤ |q_opt (c 0) 0 1| * (euclidNorm2 (vc 0)) ^ 2 := by
            calc q_opt (c 0) 0 1 * vc 0 0 * vc 0 1
                ≤ |q_opt (c 0) 0 1 * vc 0 0 * vc 0 1| := le_abs_self _
              _ = |q_opt (c 0) 0 1| * (|vc 0 0| * |vc 0 1|) := by rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ |q_opt (c 0) 0 1| * (euclidNorm2 (vc 0)) ^ 2 := by
                    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    rw [sq]; exact mul_le_mul hv0_le.1 hv0_le.2 (abs_nonneg _) (euclidNorm2_nonneg _)
          linarith only [hsub]
        have he3 : q_opt (c 0) 1 1 * vc 0 1 * vc 0 1 ≤ |q_opt (c 0) 1 1| * (euclidNorm2 (vc 0)) ^ 2 := by
          calc q_opt (c 0) 1 1 * vc 0 1 * vc 0 1
              ≤ |q_opt (c 0) 1 1 * vc 0 1 * vc 0 1| := le_abs_self _
            _ = |q_opt (c 0) 1 1| * (|vc 0 1| * |vc 0 1|) := by rw [abs_mul, abs_mul, mul_assoc]
            _ ≤ |q_opt (c 0) 1 1| * (euclidNorm2 (vc 0)) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [sq]; exact mul_le_mul hv0_le.2 hv0_le.2 (abs_nonneg _) (euclidNorm2_nonneg _)
        have hvn_sq : (euclidNorm2 (vc 0)) ^ 2 ≤ (4 * r_conv) ^ 2 := by
          have hb := hvc_bd 0 h0_dom
          rw [sq, sq]
          exact mul_le_mul hb hb (euclidNorm2_nonneg _) (by positivity)
        calc q_opt (c 0) 0 0 * vc 0 0 * vc 0 0 +
              2 * (q_opt (c 0) 0 1 * vc 0 0 * vc 0 1) +
              q_opt (c 0) 1 1 * vc 0 1 * vc 0 1
            ≤ (|q_opt (c 0) 0 0| + 2 * |q_opt (c 0) 0 1| + |q_opt (c 0) 1 1|) *
                (euclidNorm2 (vc 0)) ^ 2 := by linarith only [he1, he2, he3]
          _ ≤ M_qβ ^ 2 * (4 * r_conv) ^ 2 :=
                mul_le_mul hsum_le hvn_sq (sq_nonneg _) (sq_nonneg _)
          _ = (M_qβ * (4 * r_conv)) ^ 2 := by ring
      have hM_qβ_pos : 0 < M_qβ := lt_of_lt_of_le zero_lt_one hM_qβ_ge
      have hrt := Real.sqrt_le_sqrt hqf_le
      rw [Real.sqrt_sq (by positivity)] at hrt
      dsimp [k]
      have hcomm : M_qβ * (4 * r_conv) = 4 * M_qβ * r_conv := by ring
      linarith only [hrt, hcomm]
    have hg_ϕ_abs : ∀ u ∈ I_dom, |g_ϕ u| ≤ 8 * M_qβ * r_conv := by
      intro u hu
      have hmax_u : f_qβ (c u) ≤ M_qβ := hp_qβ_max (hc_Kp0 u hu)
      have hb_sum : |β_fl 0 (c u)| + |β_fl 1 (c u)| ≤ M_qβ := by
        dsimp [f_qβ] at hmax_u
        have hnn := Real.sqrt_nonneg (|q_opt (c u) 0 0| + 2 * |q_opt (c u) 0 1| + |q_opt (c u) 1 1|)
        linarith only [hmax_u, hnn]
      have hv0_le : |vc u 0| ≤ 4 * r_conv :=
        le_trans (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (vc u) 0).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd u hu)
      have hv1_le : |vc u 1| ≤ 4 * r_conv :=
        le_trans (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (vc u) 1).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd u hu)
      have hβv : |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1| ≤ 4 * M_qβ * r_conv := by
        calc |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1|
            ≤ |β_fl 0 (c u) * vc u 0| + |β_fl 1 (c u) * vc u 1| := abs_add_le _ _
          _ = |β_fl 0 (c u)| * |vc u 0| + |β_fl 1 (c u)| * |vc u 1| := by rw [abs_mul, abs_mul]
          _ ≤ |β_fl 0 (c u)| * (4 * r_conv) + |β_fl 1 (c u)| * (4 * r_conv) :=
                add_le_add (mul_le_mul_of_nonneg_left hv0_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hv1_le (abs_nonneg _))
          _ = (|β_fl 0 (c u)| + |β_fl 1 (c u)|) * (4 * r_conv) := (add_mul _ _ _).symm
          _ ≤ M_qβ * (4 * r_conv) := mul_le_mul_of_nonneg_right hb_sum (by positivity)
          _ = 4 * M_qβ * r_conv := by ring
      have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
      dsimp [g_ϕ]
      calc |k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)|
          ≤ |k| + |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1| := abs_sub _ _
        _ ≤ 4 * M_qβ * r_conv + 4 * M_qβ * r_conv := by
              rw [abs_of_nonneg hk_nn]; exact add_le_add hk_bd hβv
        _ = 8 * M_qβ * r_conv := by ring
    have hϕ_in_box : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), ϕ t ∈ Icc (-δ_ϕ / 2) (δ_ϕ / 2) := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Icc (-1 / 8 : ℝ) (9 / 8) := ⟨by norm_num, by norm_num⟩
      have hseg : uIcc 0 t ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
        (convex_Icc (-1 / 8 : ℝ) (9 / 8)).ordConnected.uIcc_subset h0_mem ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ϕ) (f' := g_ϕ) (C := 8 * M_qβ * r_conv)
        (fun r hr => (hϕ_hd_on r (hseg hr)).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          exact hg_ϕ_abs r ⟨by linarith only [(hseg hr).1], by linarith only [(hseg hr).2]⟩)
        (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
      rw [hϕ_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hr_le : r_conv ≤ δ_ϕ / (32 * M_qβ) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hM_qβ_pos : 0 < M_qβ := lt_of_lt_of_le zero_lt_one hM_qβ_ge
      have h16 : 16 * M_qβ * r_conv ≤ δ_ϕ / 2 := by
        have h1 : 16 * M_qβ * r_conv ≤ 16 * M_qβ * (δ_ϕ / (32 * M_qβ)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
        have h2 : 16 * M_qβ * (δ_ϕ / (32 * M_qβ)) = δ_ϕ / 2 := by
          field_simp [ne_of_gt hM_qβ_pos]; ring
        linarith only [h1, h2]
      have hϕ_abs : |ϕ t| ≤ δ_ϕ / 2 := by
        calc |ϕ t|
            ≤ 8 * M_qβ * r_conv * |t| := hmvt
          _ ≤ 8 * M_qβ * r_conv * 2 :=
              mul_le_mul_of_nonneg_left ht_abs (by positivity)
          _ = 16 * M_qβ * r_conv := by ring
          _ ≤ δ_ϕ / 2 := h16
      obtain ⟨h1, h2⟩ := abs_le.mp hϕ_abs
      exact ⟨by linarith only [h1], h2⟩
    let z_c : ℝ → Vec3 := fun t => ![ϕ t, c t 0, c t 1]
    let vz_c : ℝ → Vec3 := fun t => ![g_ϕ t, vc t 0, vc t 1]
    let aϕ_c : ℝ → ℝ := fun t =>
      -((∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β_fl b) (c t) * vc t a * vc t b) +
        (β_fl 0 (c t) * ac t 0 + β_fl 1 (c t) * ac t 1))
    let az_c : ℝ → Vec3 := fun t => ![aϕ_c t, ac t 0, ac t 1]
    have hz_Kz0 : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), z_c t ∈ K_z0 := fun t ht =>
      ⟨(ϕ t, c t), ⟨hϕ_in_box t ht, hc_Kp0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
       by ext i; fin_cases i <;> rfl⟩
    have hz_Bz : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), z_c t ∈ B_z :=
      fun t ht => hKz0_sub_Bz (hz_Kz0 t ht)
    let γ : ℝ → Vec3 := fun t => Ψ_flow (z_c t)
    let V : ℝ → Vec3 := fun t => (jacMatrix3 Ψ_flow (z_c t)).mulVec (vz_c t)
    let A_raw : ℝ → Vec3 := fun t =>
      fun m =>
        (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) * vz_c t a * vz_c t b)
    have hIoo_exc_sub : Ioo u₁ u₂ ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
      fun t ht => ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
    have hIcc_exc_sub : Icc u₁ u₂ ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
      fun t ht => ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
    have hz_cd_sub : ContDiffOn ℝ (⊤ : ℕ∞) z_c (Ioo (-1 / 8 : ℝ) (9 / 8)) := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hsub : Ioo (-1 / 8 : ℝ) (9 / 8) ⊆ I_dom :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      fin_cases i
      · exact hϕ_cd.contDiffOn
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn
          hc_cd).mono hsub
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn
          hc_cd).mono hsub
    have hγ_cd_sub : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-1 / 8 : ℝ) (9 / 8)) :=
      (contDiffOn_pi.mpr hΨ_cd_Bz).comp hz_cd_sub fun t ht => hz_Bz t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hγ_cd_exc : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo u₁ u₂) :=
      hγ_cd_sub.mono fun t ht => ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
    have hγ_erg_exc : ∀ t ∈ Ioo u₁ u₂, γ t ∈ S.openErgoregion3 :=
      fun t ht => hBz_erg (z_c t) (hz_Bz t (hIoo_exc_sub ht))
    have hopt_lift_exc : ∀ t ∈ Ioo u₁ u₂,
        (∀ i : Fin 3, HasDerivAt (fun r => z_c r i) (vz_c t i) t) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => vz_c r i) (az_c t i) t) ∧
        quadForm3 (h_opt3 (z_c t)) (vz_c t) = 0 ∧
        ∃ κ : ℝ, ∀ m : Fin 3,
          az_c t m + ∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 h_opt3 (z_c t) m i j * vz_c t i * vz_c t j =
          κ * vz_c t m := by
      intro t ht
      have ht_dom : t ∈ I_dom := ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
      have hct_U₂ : c t ∈ U₂ := hc_U₂ t ht_dom
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      have hdβ_t : pderiv2 0 (β_fl 1) (c t) = pderiv2 1 (β_fl 0) (c t) := by
        have hpr : projYS3 (z_c t) = c t := by ext a; fin_cases a <;> rfl
        rw [← hpr]; exact (hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).2.2
      obtain ⟨hz_hd_t, hgϕ_hd_t, hnull_t, hpre_t⟩ :=
        opticalWarpedMetric3_null_pregeodesic
          (hρ_sq_pos (c t) hct_U₂)
          (((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le (by simp)).differentiableAt
            one_ne_zero)
          (fun a => (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (fun a b => (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (by filter_upwards [hU₂_open.mem_nhds hct_U₂] with w hw; exact hq_opt_symm w hw)
          (hq_opt_det (c t) hct_U₂)
          hdβ_t
          (by filter_upwards [isOpen_Ioo.mem_nhds ht_dom] with r hr; exact hc_hd r hr)
          (hvc_hd t ht_dom)
          (hc_geod t ht_dom)
          (hk_sq t ht_dom)
          (hϕ_hd_on t (hIoo_exc_sub ht))
      refine ⟨hz_hd_t, ?_, hnull_t, hpre_t⟩
      intro i; fin_cases i
      · exact hgϕ_hd_t
      · exact hvc_hd t ht_dom 0
      · exact hvc_hd t ht_dom 1
    have hγ_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (V t i) t := by
      intro t ht i
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) (z_c t) :=
        (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds hz_t_Bz)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec3 hΨ_d (hopt_lift_exc t ht).1
      have hval : dirDeriv3 (fun w => Ψ_flow w i) (z_c t) (vz_c t) = V t i := by
        unfold dirDeriv3 V jacMatrix3
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rwa [hval] at hc
    have hV_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ m : Fin 3, HasDerivAt (fun r => V r m) (A_raw t m) t := by
      intro t ht m
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hJ_hd : ∀ d : Fin 3,
          HasDerivAt (fun r => jacMatrix3 Ψ_flow (z_c r) m d)
            (∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) t := by
        intro d
        have hJ_d : DifferentiableAt ℝ (fun w => jacMatrix3 Ψ_flow w m d) (z_c t) :=
          (((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz m d).contDiffAt
            (hBz_open.mem_nhds hz_t_Bz)).of_le (by simp)).differentiableAt one_ne_zero
        exact hasDerivAt_comp_vec3 hJ_d (hopt_lift_exc t ht).1
      have hsum : HasDerivAt
          (fun r => ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c r) m d * vz_c r d)
          (∑ d : Fin 3,
            ((∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) *
              vz_c t d +
             jacMatrix3 Ψ_flow (z_c t) m d * az_c t d)) t :=
        HasDerivAt.fun_sum fun d _ => (hJ_hd d).mul ((hopt_lift_exc t ht).2.1 d)
      have heq_val :
          (∑ d : Fin 3,
            ((∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) *
              vz_c t d +
             jacMatrix3 Ψ_flow (z_c t) m d * az_c t d)) = A_raw t m := by
        dsimp [A_raw]; simp only [Fin.sum_univ_three]; ring
      rw [heq_val] at hsum
      have hfn : (fun r => V r m) = fun r => ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c r) m d * vz_c r d := by
        ext r; dsimp [V]; simp [Matrix.mulVec, dotProduct]
      rwa [hfn]
    have hV_ne_exc : ∀ t ∈ Ioo u₁ u₂, V t ≠ 0 := by
      intro t ht h0
      have ht_dom : t ∈ I_dom := ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
      have hvz_ne : vz_c t ≠ 0 := by
        intro hz0
        apply hvc_ne t ht_dom
        ext a; fin_cases a
        · exact congr_fun hz0 1
        · exact congr_fun hz0 2
      have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (z_c t)).det :=
        hdet_Bz (z_c t) (hz_Bz t (hIoo_exc_sub ht))
      have := congr_arg (jacMatrix3 Ψ_flow (z_c t))⁻¹.mulVec h0
      dsimp [V] at this
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact hvz_ne this
    have hV_null_exc : ∀ t ∈ Ioo u₁ u₂, quadForm3 (h (γ t)) (V t) = 0 := by
      intro t ht
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      have hpull : quadForm3 (h (γ t)) (V t) = quadForm3 (h_fl (z_c t)) (vz_c t) := by
        dsimp [γ, V, h_fl]; unfold pullbackMetric3 quadForm3 bilinForm3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      dsimp [h_fl, h] at hpull
      rw [hpull, (hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).1]
      exact (hopt_lift_exc t ht).2.2.1
    have hV_pre_exc : ∀ t ∈ Ioo u₁ u₂, ∃ κ : ℝ, ∀ m : Fin 3,
        A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 h (γ t) m i j * V t i * V t j = κ * V t m := by
      intro t ht
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      obtain ⟨κ, hκ⟩ := (hopt_lift_exc t ht).2.2.2
      refine ⟨κ, fun m => ?_⟩
      have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (z_c t)).det :=
        hdet_Bz (z_c t) hz_t_Bz
      have hmaps_Bz_erg : MapsTo Ψ_flow B_z S.openErgoregion3 := fun w hw => hBz_erg w hw
      have hchr_mul : ∀ a b : Fin 3,
          pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h (γ t) m i j *
                jacMatrix3 Ψ_flow (z_c t) i a * jacMatrix3 Ψ_flow (z_c t) j b =
            ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              christoffel3 h_opt3 (z_c t) d a b := by
        intro a b
        have hc1 := christoffel3_pullbackMetric3_mulVec hBz_open S.isOpen_openErgoregion3
          hmaps_Bz_erg (fun i j => (hh_cd_Ω i j).mono fun _ hq => S.Q_sub_Ω₃ hq.1)
          hh_symm_erg hh_det_erg hΨ_cd_Bz hz_t_Bz hJ_unit m a b
        rw [← hc1]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [h, h_opt3]
        rw [(hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).2.1 d a b]
      have hlhs :
          A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h (γ t) m i j * V t i * V t j =
            ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              (az_c t d + ∑ a : Fin 3, ∑ b : Fin 3,
                christoffel3 h_opt3 (z_c t) d a b * vz_c t a * vz_c t b) := by
        calc A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h (γ t) m i j * V t i * V t j
            = (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
              ∑ a : Fin 3, ∑ b : Fin 3,
                (pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) +
                  ∑ i : Fin 3, ∑ j : Fin 3,
                    christoffel3 h (γ t) m i j *
                      jacMatrix3 Ψ_flow (z_c t) i a * jacMatrix3 Ψ_flow (z_c t) j b) *
                vz_c t a * vz_c t b := by
              dsimp [A_raw, V]
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          _ = (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
              ∑ a : Fin 3, ∑ b : Fin 3,
                (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
                  christoffel3 h_opt3 (z_c t) d a b) * vz_c t a * vz_c t b := by
              simp_rw [hchr_mul]
          _ = ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              (az_c t d + ∑ a : Fin 3, ∑ b : Fin 3,
                christoffel3 h_opt3 (z_c t) d a b * vz_c t a * vz_c t b) := by
              simp only [Fin.sum_univ_three]; ring
      rw [hlhs]; simp_rw [hκ]
      dsimp [V]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    -- Bound on `Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ ε₀ / 2` on `Ioo u₁ u₂`
    have hX₄_le : ∀ t ∈ Ioo u₁ u₂,
        Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ ε₀ / 2 := by
      intro t ht
      have ht_dom : t ∈ I_dom := ⟨by linarith only [ht.1, hu₁_mem.1.1], by linarith only [ht.2, hu₂_mem.1.2]⟩
      have hz_K : z_c t ∈ K_z0 := hz_Kz0 t (hIoo_exc_sub ht)
      have hz_B : z_c t ∈ B_z := hKz0_sub_Bz hz_K
      have hM_qβ_pos : 0 < M_qβ := lt_of_lt_of_le zero_lt_one hM_qβ_ge
      have hM_J_pos : 0 < M_J := lt_of_lt_of_le zero_lt_one hM_J_ge
      have hM_g0_pos : 0 < M_g0 := lt_of_lt_of_le zero_lt_one hM_g0_ge
      let B_vz : ℝ := 8 * M_qβ * r_conv
      have hB_vz_nn : 0 ≤ B_vz := by dsimp [B_vz]; positivity
      have h4r_le_Bvz : 4 * r_conv ≤ B_vz := by
        dsimp [B_vz]
        have h1 : 1 * (4 * r_conv) ≤ (2 * M_qβ) * (4 * r_conv) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_qβ_ge]) (by positivity)
        have h2 : (2 * M_qβ) * (4 * r_conv) = 8 * M_qβ * r_conv := by ring
        linarith only [h1, h2]
      have hvz_le : ∀ j : Fin 3, |vz_c t j| ≤ B_vz := by
        intro j; fin_cases j
        · exact hg_ϕ_abs t ht_dom
        · have hv0 : |vc t 0| ≤ 4 * r_conv :=
            le_trans (by simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (vc t) 0).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd t ht_dom)
          dsimp [vz_c]; exact hv0.trans h4r_le_Bvz
        · have hv1 : |vc t 1| ≤ 4 * r_conv :=
            le_trans (by simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (vc t) 1).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd t ht_dom)
          dsimp [vz_c]; exact hv1.trans h4r_le_Bvz
      have hV_coord : ∀ i : Fin 3, |V t i| ≤ M_J * B_vz := by
        intro i
        have hJ_le : f_J (z_c t) ≤ M_J := hz_J_max hz_K
        have hrow_le : (∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) i j|) ≤ M_J := by
          have h1 : (∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) i j|) ≤
              ∑ a : Fin 3, ∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) a j| :=
            Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) a j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp [f_J] at hJ_le; linarith only [h1, hJ_le]
        dsimp [V, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin 3, jacMatrix3 Ψ_flow (z_c t) i j * vz_c t j|
            ≤ ∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) i j * vz_c t j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) i j| * B_vz :=
                Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvz_le j) (abs_nonneg _)
          _ = (∑ j : Fin 3, |jacMatrix3 Ψ_flow (z_c t) i j|) * B_vz := (Finset.sum_mul _ _ _).symm
          _ ≤ M_J * B_vz := mul_le_mul_of_nonneg_right hrow_le hB_vz_nn
      have hMB_nn : 0 ≤ M_J * B_vz := mul_nonneg (le_of_lt hM_J_pos) hB_vz_nn
      have hV_norm_le : euclidNorm3 (V t) ≤ 2 * M_J * B_vz := by
        have hsq : euclidSqFin 3 (V t) ≤ (2 * M_J * B_vz) ^ 2 := by
          unfold euclidSqFin; simp only [Fin.sum_univ_three]
          have h0 : (V t 0) ^ 2 ≤ (M_J * B_vz) ^ 2 := by
            rw [← sq_abs (V t 0)]
            exact sq_le_sq' (by linarith only [abs_nonneg (V t 0), hMB_nn]) (hV_coord 0)
          have h1 : (V t 1) ^ 2 ≤ (M_J * B_vz) ^ 2 := by
            rw [← sq_abs (V t 1)]
            exact sq_le_sq' (by linarith only [abs_nonneg (V t 1), hMB_nn]) (hV_coord 1)
          have h2 : (V t 2) ^ 2 ≤ (M_J * B_vz) ^ 2 := by
            rw [← sq_abs (V t 2)]
            exact sq_le_sq' (by linarith only [abs_nonneg (V t 2), hMB_nn]) (hV_coord 2)
          have h4sq : 3 * (M_J * B_vz) ^ 2 ≤ (2 * M_J * B_vz) ^ 2 := by
            have hnn : 0 ≤ (M_J * B_vz) ^ 2 := sq_nonneg _
            have hid : (2 * M_J * B_vz) ^ 2 = 4 * (M_J * B_vz) ^ 2 := by ring
            linarith only [hnn, hid]
          linarith only [h0, h1, h2, h4sq]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have hg00_pos : 0 < S.g (spacetimePoint4 0 (γ t)) 0 0 := hg00_pos_Bz (z_c t) hz_B
      have hhor0 : |(horLift4 S (γ t) (V t)) 0| ≤ M_g0 * euclidNorm3 (V t) := by
        unfold horLift4
        simp only [spacetimePoint4, Fin.cases_zero, abs_div, abs_neg, abs_of_pos hg00_pos]
        have hnum : |∑ i : Fin 3, S.g (spacetimePoint4 0 (γ t)) 0 i.succ * V t i| ≤
            (∑ i : Fin 3, |S.g (spacetimePoint4 0 (γ t)) 0 i.succ|) * euclidNorm3 (V t) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hvi : |V t i| ≤ euclidNorm3 (V t) := by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm (V t) i).trans (norm_pi_le_euclidNorm3 _)
          exact mul_le_mul_of_nonneg_left hvi (abs_nonneg _)
        have hfg_le : f_g0 (z_c t) ≤ M_g0 := hz_g0_max hz_K
        have hrat_le : (∑ i : Fin 3, |S.g (spacetimePoint4 0 (γ t)) 0 i.succ|) /
            S.g (spacetimePoint4 0 (γ t)) 0 0 ≤ M_g0 := by
          dsimp [f_g0, γ] at hfg_le ⊢; linarith only [hfg_le]
        calc |∑ i : Fin 3, S.g (spacetimePoint4 0 (γ t)) 0 i.succ * V t i| /
                S.g (spacetimePoint4 0 (γ t)) 0 0
            ≤ ((∑ i : Fin 3, |S.g (spacetimePoint4 0 (γ t)) 0 i.succ|) * euclidNorm3 (V t)) /
                S.g (spacetimePoint4 0 (γ t)) 0 0 :=
              div_le_div_of_nonneg_right hnum hg00_pos.le
          _ = ((∑ i : Fin 3, |S.g (spacetimePoint4 0 (γ t)) 0 i.succ|) /
                S.g (spacetimePoint4 0 (γ t)) 0 0) * euclidNorm3 (V t) := by ring
          _ ≤ M_g0 * euclidNorm3 (V t) :=
              mul_le_mul_of_nonneg_right hrat_le (euclidNorm3_nonneg _)
      have hsq4 : euclidSq4 (horLift4 S (γ t) (V t)) ≤ (K_vel * r_conv) ^ 2 := by
        have hsp : spatialProj4 (horLift4 S (γ t) (V t)) = V t :=
          spatialProj4_horLift4 S (γ t) (V t)
        have hv1 : (horLift4 S (γ t) (V t)) 1 = V t 0 := by rw [← hsp]; rfl
        have hv2 : (horLift4 S (γ t) (V t)) 2 = V t 1 := by rw [← hsp]; rfl
        have hv3 : (horLift4 S (γ t) (V t)) 3 = V t 2 := by rw [← hsp]; rfl
        have h3_eq : (V t 0) ^ 2 + (V t 1) ^ 2 + (V t 2) ^ 2 = (euclidNorm3 (V t)) ^ 2 := by
          unfold euclidNorm3 euclidNormSq3
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp only [Fin.sum_univ_three]
        have hMge_nn : 0 ≤ M_g0 * euclidNorm3 (V t) :=
          mul_nonneg (le_of_lt hM_g0_pos) (euclidNorm3_nonneg (V t))
        have h0_sq : ((horLift4 S (γ t) (V t)) 0) ^ 2 ≤ (M_g0 * euclidNorm3 (V t)) ^ 2 := by
          rw [← sq_abs ((horLift4 S (γ t) (V t)) 0)]
          exact sq_le_sq' (by linarith only [abs_nonneg ((horLift4 S (γ t) (V t)) 0), hMge_nn]) hhor0
        have h1_le_Mg2 : 1 ≤ M_g0 ^ 2 := by
          rw [sq]; simpa using mul_le_mul hM_g0_ge hM_g0_ge zero_le_one (le_of_lt hM_g0_pos)
        have hV_sq_le : (euclidNorm3 (V t)) ^ 2 ≤ (2 * M_J * B_vz) ^ 2 := by
          rw [sq, sq]
          exact mul_le_mul hV_norm_le hV_norm_le (euclidNorm3_nonneg _) (by positivity)
        have h8_le_9 : (2 * M_g0 ^ 2) * (2 * M_J * B_vz) ^ 2 ≤ (3 * M_g0 * M_J * B_vz) ^ 2 := by
          have hnn : 0 ≤ (M_g0 * M_J * B_vz) ^ 2 := sq_nonneg _
          have hid1 : (2 * M_g0 ^ 2) * (2 * M_J * B_vz) ^ 2 = 8 * (M_g0 * M_J * B_vz) ^ 2 := by ring
          have hid2 : (3 * M_g0 * M_J * B_vz) ^ 2 = 9 * (M_g0 * M_J * B_vz) ^ 2 := by ring
          linarith only [hnn, hid1, hid2]
        unfold euclidSq4 euclidSqFin
        simp only [Fin.sum_univ_four, Fin.isValue, hv1, hv2, hv3]
        calc ((horLift4 S (γ t) (V t)) 0) ^ 2 + (V t 0) ^ 2 + (V t 1) ^ 2 + (V t 2) ^ 2
            ≤ (M_g0 * euclidNorm3 (V t)) ^ 2 + (euclidNorm3 (V t)) ^ 2 := by linarith only [h0_sq, h3_eq]
          _ = (M_g0 ^ 2 + 1) * (euclidNorm3 (V t)) ^ 2 := by ring
          _ ≤ (2 * M_g0 ^ 2) * (2 * M_J * B_vz) ^ 2 :=
                mul_le_mul (by linarith only [h1_le_Mg2]) hV_sq_le (sq_nonneg _) (by positivity)
          _ ≤ (3 * M_g0 * M_J * B_vz) ^ 2 := h8_le_9
          _ = (K_vel * r_conv) ^ 2 := by dsimp [K_vel, B_vz]; ring
      have hrt := Real.sqrt_le_sqrt hsq4
      rw [Real.sqrt_sq (by positivity)] at hrt
      have hr_le : r_conv ≤ ε₀ / (2 * K_vel) := min_le_right _ _
      have hK_le : K_vel * r_conv ≤ ε₀ / 2 := by
        have h1 : K_vel * r_conv ≤ K_vel * (ε₀ / (2 * K_vel)) :=
          mul_le_mul_of_nonneg_left hr_le (le_of_lt hK_vel_pos)
        have h2 : K_vel * (ε₀ / (2 * K_vel)) = ε₀ / 2 := by
          field_simp [ne_of_gt hK_vel_pos]
        linarith only [h1, h2]
      exact hrt.trans hK_le
    -- Lift `[a_n, b_n] ⊂ (u₁, u₂)` and pass to a subsequence limit in `8D` geodesic flow
    let a_n : ℕ → ℝ := fun n => u₁ + (u₀ - u₁) / ((n : ℝ) + 2)
    let b_n : ℕ → ℝ := fun n => u₂ - (u₂ - u₀) / ((n : ℝ) + 2)
    have hab_props : ∀ n : ℕ,
        u₁ < a_n n ∧ a_n n < u₀ ∧ u₀ < b_n n ∧ b_n n < u₂ := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1_lt : (1 : ℝ) < (n : ℝ) + 2 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith only [hnn]
      have hfp1 : 0 < (u₀ - u₁) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu₁_lt_u0) hden
      have hfl1 : (u₀ - u₁) / ((n : ℝ) + 2) < u₀ - u₁ :=
        div_lt_self (sub_pos.mpr hu₁_lt_u0) h1_lt
      have hfp2 : 0 < (u₂ - u₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu0_lt_u2) hden
      have hfl2 : (u₂ - u₀) / ((n : ℝ) + 2) < u₂ - u₀ :=
        div_lt_self (sub_pos.mpr hu0_lt_u2) h1_lt
      exact ⟨by dsimp [a_n]; linarith only [hfp1], by dsimp [a_n]; linarith only [hfl1],
             by dsimp [b_n]; linarith only [hfl2], by dsimp [b_n]; linarith only [hfp2]⟩
    have han_tend : Tendsto a_n atTop (𝓝 u₁) := by
      have hd : Tendsto (fun n : ℕ => (u₀ - u₁) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := u₀ - u₁)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a_n] using (tendsto_const_nhds (x := u₁)).add hd
    have hbn_tend : Tendsto b_n atTop (𝓝 u₂) := by
      have hd : Tendsto (fun n : ℕ => (u₂ - u₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := u₂ - u₀)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [b_n] using (tendsto_const_nhds (x := u₂)).sub hd
    let K_q0 : Set Vec3 := Ψ_flow '' K_z0
    have hK_q0_cpt : IsCompact K_q0 :=
      hK_z0_cpt.image_of_continuousOn ((contDiffOn_pi.mpr hΨ_cd_Bz).continuousOn.mono hKz0_sub_Bz)
    have hK_q0_sub_Q : K_q0 ⊆ S.Q := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hBz_erg _ (hKz0_sub_Bz hz)).1
    let mk8 : (ℝ × Vec3) × Vec4 → (Fin 8 → ℝ) :=
      fun p => pack44 (spacetimePoint4 p.1.1 p.1.2) p.2
    have hmk8_cont : Continuous mk8 := by
      refine continuous_pi fun k => ?_
      dsimp [mk8, pack44]
      split_ifs with hk
      · exact ((continuous_apply (⟨k.1, hk⟩ : Fin 4)).comp
          contDiff_spacetimePoint4.continuous).comp continuous_fst
      · exact (continuous_apply (⟨k.1 - 4, by omega⟩ : Fin 4)).comp continuous_snd
    let K_8 : Set (Fin 8 → ℝ) :=
      mk8 '' ((Icc (-(ε₀ / 2)) (ε₀ / 2) ×ˢ K_q0) ×ˢ euclidSphere4)
    have hK_8_cpt : IsCompact K_8 :=
      ((isCompact_Icc.prod hK_q0_cpt).prod isCompact_euclidSphere4).image hmk8_cont
    let U_8 : Set (Fin 8 → ℝ) := {w | unpackX44 w ∈ stationaryCylinder4 S.Ω₃}
    have hU_8_open : IsOpen U_8 :=
      (isOpen_stationaryCylinder4 S.isOpen_Ω₃).preimage contDiff_unpackX44.continuous
    have hK_8_sub_U_8 : K_8 ⊆ U_8 := by
      intro _ hw
      rcases hw with ⟨p8, hmem, rfl⟩
      have hq : p8.1.2 ∈ K_q0 := hmem.1.2
      show unpackX44 (pack44 (spacetimePoint4 p8.1.1 p8.1.2) p8.2) ∈ stationaryCylinder4 S.Ω₃
      rw [unpackX44_pack44]
      exact (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ p8.1.1 p8.1.2).mpr
        (S.Q_sub_Ω₃ (hK_q0_sub_Q hq))
    obtain ⟨V₁_8, F_cut_8, Φ_8, hV₁_8_open, hK8_V₁8, _, hF_cut_8_cd, hF_cut_8_eq,
      hΦ_8_cd, hΦ_8_zero, _, hΦ_8_ode⟩ :=
      exists_global_cutoff_ode_flow_fin hU_8_open hK_8_cpt hK_8_sub_U_8
        (contDiffOn_euclidGeodVec8 S)
    have hlift_seq : ∀ n : ℕ,
        ∃ (S_n s_mid_n : ℝ) (v_init_n : Vec4),
          0 ≤ s_mid_n ∧ s_mid_n ≤ S_n ∧ S_n ≤ ε₀ / 2 ∧
          v_init_n ∈ euclidSphere4 ∧
          quadForm4 (S.g (spacetimePoint4 0 (γ (a_n n)))) v_init_n = 0 ∧
          bilinForm4 (S.g (spacetimePoint4 0 (γ (a_n n))))
            (stationaryVec4 (spacetimePoint4 0 (γ (a_n n)))) v_init_n = 0 ∧
          (∀ s ∈ Icc 0 S_n,
            Φ_8 s (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n) ∈ K_8) ∧
          spatialProj4
            (unpackX44 (Φ_8 S_n (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n))) =
              γ (b_n n) ∧
          spatialProj4
            (unpackX44 (Φ_8 s_mid_n (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n))) =
              γ u₀ := by
      intro n
      obtain ⟨h1, h2, h3, h4⟩ := hab_props n
      have hab_le : a_n n ≤ b_n n := le_of_lt (lt_trans h2 h3)
      obtain ⟨hSn_nn, _, γ_raw, v_raw, hsp0, hspS, hproj_in, hproj_hit, hγ_raw_hd, hv_raw_hd,
        hconstr_raw⟩ :=
        lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4 S h1 hab_le h4
          hγ_cd_exc hγ_erg_exc hγ_hd_exc hV_hd_exc hV_ne_exc hV_null_exc hV_pre_exc
      let S_n : ℝ := ∫ t in a_n n..b_n n, Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))
      have hSn_le : S_n ≤ ε₀ / 2 := by
        have hX_cont : ContinuousOn
            (fun t => Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))) (Icc (a_n n) (b_n n)) := by
          have hsub_exc : Icc (a_n n) (b_n n) ⊆ Ioo u₁ u₂ :=
            fun t ht => ⟨lt_of_lt_of_le h1 ht.1, lt_of_le_of_lt ht.2 h4⟩
          have hV_cd_exc : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo u₁ u₂) := by
            rw [contDiffOn_pi]; intro i t ht
            have hγi : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => γ r i) t :=
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
                hγ_cd_exc).contDiffAt (isOpen_Ioo.mem_nhds ht))
            have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => fderiv ℝ (fun s => γ s i) r 1) t :=
              (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
                (hγi.fderiv_right (by simp))
            have hev : (fun r => V r i) =ᶠ[𝓝 t] fun r => fderiv ℝ (fun s => γ s i) r 1 := by
              filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
              rw [(hγ_hd_exc r hr i).hasFDerivAt.fderiv]; simp
            exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt
          have hhor_cont : ContinuousOn (fun t => horLift4 S (γ t) (V t)) (Ioo u₁ u₂) := by
            refine continuousOn_pi.mpr fun μ => ?_
            refine Fin.cases ?_ (fun i => ?_) μ
            · have hpt : ContinuousOn (fun t => spacetimePoint4 0 (γ t)) (Ioo u₁ u₂) :=
                contDiff_spacetimePoint4.continuous.comp_continuousOn
                  (continuousOn_const.prodMk hγ_cd_exc.continuousOn)
              have hmaps_pt : MapsTo (fun t => spacetimePoint4 0 (γ t)) (Ioo u₁ u₂)
                  (stationaryCylinder4 S.Ω₃) :=
                fun t ht => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
                  (S.Q_sub_Ω₃ (hγ_erg_exc t ht).1)
              have hnum : ContinuousOn
                  (fun t => -(∑ j : Fin 3, S.g (spacetimePoint4 0 (γ t)) 0 j.succ * V t j))
                  (Ioo u₁ u₂) :=
                (continuousOn_finsetSum Finset.univ fun j _ =>
                  ((S.vacuum.smooth 0 j.succ).continuousOn.comp hpt hmaps_pt).mul
                    ((continuous_apply j).comp_continuousOn hV_cd_exc.continuousOn)).neg
              have hden : ContinuousOn (fun t => S.g (spacetimePoint4 0 (γ t)) 0 0) (Ioo u₁ u₂) :=
                (S.vacuum.smooth 0 0).continuousOn.comp hpt hmaps_pt
              exact hnum.div hden fun t ht => by
                have hp := (hγ_erg_exc t ht).2
                rw [S.killingNorm_stationary_eq_g00] at hp; exact ne_of_gt hp
            · exact (continuous_apply i).comp_continuousOn hV_cd_exc.continuousOn
          have heucl4_cont : Continuous (euclidSq4 : Vec4 → ℝ) :=
            continuous_finsetSum Finset.univ fun μ _ =>
              (continuous_pow 2).comp (continuous_apply μ)
          exact (Real.continuous_sqrt.comp heucl4_cont).comp_continuousOn
            (hhor_cont.mono hsub_exc)
        have hint_le : S_n ≤ ∫ _ in a_n n..b_n n, (ε₀ / 2) :=
          intervalIntegral.integral_mono_on hab_le
            (by
              have hX_u : ContinuousOn
                  (fun t => Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))) (uIcc (a_n n) (b_n n)) := by
                rwa [uIcc_of_le hab_le]
              exact hX_u.intervalIntegrable)
            intervalIntegrable_const
            (fun t ht => hX₄_le t ⟨lt_of_lt_of_le h1 ht.1, lt_of_le_of_lt ht.2 h4⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        have hba_le : b_n n - a_n n ≤ 1 := by
          linarith [h1, h4, hu₁_mem.1.1, hu₂_mem.1.2]
        calc S_n ≤ (b_n n - a_n n) * (ε₀ / 2) := hint_le
          _ ≤ 1 * (ε₀ / 2) := mul_le_mul_of_nonneg_right hba_le (by linarith [hε₀])
          _ = ε₀ / 2 := one_mul _
      obtain ⟨s_mid_n, hs_mid_Icc, hsp_mid⟩ := hproj_hit u₀ ⟨le_of_lt h2, le_of_lt h3⟩
      let γ_sh : ℝ → Vec4 := fun s => stationaryFlow4 (-γ_raw 0 0) (γ_raw s)
      have hsp_sh : ∀ s : ℝ, spatialProj4 (γ_sh s) = spatialProj4 (γ_raw s) := by
        intro s; ext i; simp [γ_sh, stationaryFlow4, spatialProj4]
      have hγ_sh_0 : γ_sh 0 = spacetimePoint4 0 (γ (a_n n)) := by
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ
        · simp [γ_sh, stationaryFlow4, spacetimePoint4]
        · have := congr_fun hsp0 i
          simpa [γ_sh, stationaryFlow4, spacetimePoint4, spatialProj4] using this
      have hγ_sh_K8 : ∀ s ∈ Icc 0 S_n, pack44 (γ_sh s) (v_raw s) ∈ K_8 := by
        intro s hs
        obtain ⟨t, ht_ab, hsp_eq⟩ := hproj_in s hs
        have hsp_Kq0 : spatialProj4 (γ_sh s) ∈ K_q0 := by
          rw [hsp_sh, hsp_eq]
          exact ⟨z_c t, hz_Kz0 t (hIcc_exc_sub ⟨le_trans (le_of_lt h1) ht_ab.1,
            le_trans ht_ab.2 (le_of_lt h4)⟩), rfl⟩
        have ht_bound : γ_sh s 0 ∈ Icc (-(ε₀ / 2)) (ε₀ / 2) := by
          have hmvt : ‖γ_raw s 0 - γ_raw 0 0‖ ≤ 1 * ‖s - 0‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun r => γ_raw r 0) (f' := fun r => v_raw r 0) (C := 1)
              (fun r hr => (hγ_raw_hd r ⟨hr.1, le_trans hr.2 hs.2⟩ 0).hasDerivWithinAt)
              (fun r hr => by
                rw [Real.norm_eq_abs]
                exact abs_coord_le_one_of_mem_euclidSphere4
                  (hconstr_raw r ⟨hr.1, le_trans hr.2 hs.2⟩).1 0)
              (convex_Icc 0 s) ⟨le_refl 0, hs.1⟩ ⟨hs.1, le_refl s⟩
          rw [sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
          have h0_eq : γ_sh s 0 = γ_raw s 0 - γ_raw 0 0 := by
            simp [γ_sh, stationaryFlow4]; ring
          rw [h0_eq]
          exact abs_le.mp (le_trans (le_trans hmvt hs.2) hSn_le)
        refine ⟨((γ_sh s 0, spatialProj4 (γ_sh s)), v_raw s),
          ⟨⟨ht_bound, hsp_Kq0⟩, (hconstr_raw s hs).1⟩, ?_⟩
        dsimp [mk8]; rw [spacetimePoint4_eta]
      have hΦ_eq_sh : ∀ s ∈ Icc 0 S_n,
          Φ_8 s (pack44 (spacetimePoint4 0 (γ (a_n n))) (v_raw 0)) =
            pack44 (γ_sh s) (v_raw s) := by
        intro s hs
        have hF_cd1 : ContDiffOn ℝ 1 F_cut_8 Set.univ := (hF_cut_8_cd.of_le (by simp)).contDiffOn
        refine (ode_unique_on_Icc isOpen_univ hF_cd1
          (γ₁ := fun r => pack44 (γ_sh r) (v_raw r))
          (γ₂ := fun r => Φ_8 r (pack44 (spacetimePoint4 0 (γ (a_n n))) (v_raw 0)))
          (a := 0) (b := S_n) (t₀ := 0) ⟨le_refl 0, hSn_nn⟩
          (fun _ _ => trivial) (fun _ _ => trivial)
          (fun r hr k_idx => ?_)
          (fun r _ k_idx => hΦ_8_ode r _ k_idx)
          (by rw [hΦ_8_zero, hγ_sh_0])
          s hs).symm
        have hr_V1 : pack44 (γ_sh r) (v_raw r) ∈ V₁_8 := hK8_V₁8 (hγ_sh_K8 r hr)
        rw [hF_cut_8_eq _ hr_V1]
        dsimp [pack44, euclidGeodVec8]
        rw [unpackX44_pack44, unpackV44_pack44]
        split_ifs with hk_lt
        · let μ : Fin 4 := ⟨k_idx.1, hk_lt⟩
          change HasDerivAt (fun w => γ_sh w μ) (v_raw r μ) r
          refine Fin.cases ?_ (fun i => ?_) μ
          · have hfn : (fun w => γ_sh w 0) = fun w => γ_raw w 0 - γ_raw 0 0 := by
              ext w; simp [γ_sh, stationaryFlow4]; ring
            rw [hfn]; simpa using (hγ_raw_hd r hr 0).sub_const (γ_raw 0 0)
          · have hfn : (fun w => γ_sh w i.succ) = fun w => γ_raw w i.succ := by
              ext w; simp [γ_sh, stationaryFlow4, spatialProj4]
            rw [hfn]; exact hγ_raw_hd r hr i.succ
        · let μ : Fin 4 := ⟨k_idx.1 - 4, by omega⟩
          have hr_Ω : γ_raw r ∈ stationaryCylinder4 S.Ω₃ := by
            obtain ⟨t, ht_ab, hsp_eq⟩ := hproj_in r hr
            show spatialProj4 (γ_raw r) ∈ S.Ω₃
            rw [hsp_eq]
            exact S.Q_sub_Ω₃ (hγ_erg_exc t ⟨lt_of_lt_of_le h1 ht_ab.1, lt_of_le_of_lt ht_ab.2 h4⟩).1
          rw [show γ_sh r = stationaryFlow4 (-γ_raw 0 0) (γ_raw r) from rfl,
              euclidGeodAccelVec4_stationaryFlow4 S (-γ_raw 0 0) hr_Ω]
          exact hv_raw_hd r hr μ
      have hc0_raw := hconstr_raw 0 ⟨le_refl 0, hSn_nn⟩
      have h0_Ω : γ_raw 0 ∈ stationaryCylinder4 S.Ω₃ := by
        show spatialProj4 (γ_raw 0) ∈ S.Ω₃
        rw [hsp0]
        exact S.Q_sub_Ω₃ (hγ_erg_exc (a_n n) ⟨h1, lt_trans h2 (lt_trans h3 h4)⟩).1
      have hg_sh0 : S.g (spacetimePoint4 0 (γ (a_n n))) = S.g (γ_raw 0) := by
        rw [← hγ_sh_0]
        exact S.metric_stationaryFlow4_eq h0_Ω (-γ_raw 0 0)
      refine ⟨S_n, s_mid_n, v_raw 0, hs_mid_Icc.1, hs_mid_Icc.2, hSn_le,
        hc0_raw.1,
        by rw [hg_sh0]; exact hc0_raw.2.1,
        by
          have hst : stationaryVec4 (spacetimePoint4 0 (γ (a_n n))) = stationaryVec4 (γ_raw 0) := rfl
          rw [hg_sh0, hst]; exact hc0_raw.2.2,
        fun s hs => by rw [hΦ_eq_sh s hs]; exact hγ_sh_K8 s hs,
        by rw [hΦ_eq_sh S_n ⟨hSn_nn, le_refl S_n⟩, unpackX44_pack44, hsp_sh, hspS],
        by rw [hΦ_eq_sh s_mid_n hs_mid_Icc, unpackX44_pack44, hsp_sh, hsp_mid]⟩
    choose S_n s_mid_n v_init_n hsmid_nn hsmid_le hSn_le hv_sph hv_null0 hv_orth0
      hΦ_in_K8 hΦ_end hΦ_mid using hlift_seq
    let K_param : Set ((Vec4 × ℝ) × ℝ) :=
      (euclidSphere4 ×ˢ Icc 0 (ε₀ / 2)) ×ˢ Icc 0 (ε₀ / 2)
    have hK_param_cpt : IsCompact K_param :=
      (isCompact_euclidSphere4.prod isCompact_Icc).prod isCompact_Icc
    obtain ⟨⟨⟨v_lim0, S_lim⟩, s_mid⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
      hK_param_cpt.tendsto_subseq (x := fun n => ((v_init_n n, S_n n), s_mid_n n)) fun n =>
        ⟨⟨hv_sph n, le_trans (hsmid_nn n) (hsmid_le n), hSn_le n⟩,
         hsmid_nn n, le_trans (hsmid_le n) (hSn_le n)⟩
    have hv_tend : Tendsto (fun m => v_init_n (φ m)) atTop (𝓝 v_lim0) :=
      (continuous_fst.comp continuous_fst).tendsto _ |>.comp hφ_tend
    have hS_tend : Tendsto (fun m => S_n (φ m)) atTop (𝓝 S_lim) :=
      (continuous_snd.comp continuous_fst).tendsto _ |>.comp hφ_tend
    have hsmid_tend : Tendsto (fun m => s_mid_n (φ m)) atTop (𝓝 s_mid) :=
      continuous_snd.tendsto _ |>.comp hφ_tend
    have hsmid_Icc : s_mid ∈ Icc 0 S_lim :=
      ⟨hlim_mem.2.1, le_of_tendsto_of_tendsto hsmid_tend hS_tend
        (Eventually.of_forall fun m => hsmid_le (φ m))⟩
    have hSlim_le : S_lim ≤ ε₀ / 2 := hlim_mem.1.2.2
    have hSlim_nn : 0 ≤ S_lim := hlim_mem.1.2.1
    have hγ_cont_Icc : ContinuousOn γ (Icc u₁ u₂) :=
      hγ_cd_sub.continuousOn.mono fun t ht =>
        ⟨by linarith [ht.1, hu₁_mem.1.1], by linarith [ht.2, hu₂_mem.1.2]⟩
    have hγ_an_tend : Tendsto (fun m => γ (a_n (φ m))) atTop (𝓝 (γ u₁)) := by
      have ha_sub : Tendsto (a_n ∘ φ) atTop (𝓝 u₁) := han_tend.comp hφ_mono.tendsto_atTop
      exact (hγ_cont_Icc.continuousWithinAt ⟨le_refl u₁, le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2)⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha_sub, Eventually.of_forall fun m => by
          obtain ⟨h1, h2, h3, h4⟩ := hab_props (φ m)
          exact ⟨le_of_lt h1, le_of_lt (lt_trans h2 (lt_trans h3 h4))⟩⟩)
    have hγ_bn_tend : Tendsto (fun m => γ (b_n (φ m))) atTop (𝓝 (γ u₂)) := by
      have hb_sub : Tendsto (b_n ∘ φ) atTop (𝓝 u₂) := hbn_tend.comp hφ_mono.tendsto_atTop
      exact (hγ_cont_Icc.continuousWithinAt ⟨le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2), le_refl u₂⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hb_sub, Eventually.of_forall fun m => by
          obtain ⟨h1, h2, h3, h4⟩ := hab_props (φ m)
          exact ⟨le_of_lt (lt_trans h1 (lt_trans h2 h3)), le_of_lt h4⟩⟩)
    let z_init_n : ℕ → (Fin 8 → ℝ) :=
      fun n => pack44 (spacetimePoint4 0 (γ (a_n n))) (v_init_n n)
    let z_init_lim : Fin 8 → ℝ := pack44 (spacetimePoint4 0 (γ u₁)) v_lim0
    have hz_init_tend : Tendsto (fun m => z_init_n (φ m)) atTop (𝓝 z_init_lim) := by
      have h1 : Tendsto (fun m => (((0 : ℝ), γ (a_n (φ m))), v_init_n (φ m)))
          atTop (𝓝 (((0 : ℝ), γ u₁), v_lim0)) :=
        (tendsto_const_nhds.prodMk_nhds hγ_an_tend).prodMk_nhds hv_tend
      exact hmk8_cont.tendsto _ |>.comp h1
    let γ_lim : ℝ → Vec4 := fun s => unpackX44 (Φ_8 s z_init_lim)
    let v_lim : ℝ → Vec4 := fun s => unpackV44 (Φ_8 s z_init_lim)
    have hΦ_lim_K8 : ∀ s ∈ Icc 0 S_lim, Φ_8 s z_init_lim ∈ K_8 := by
      intro s hs
      let s_cl : ℕ → ℝ := fun m => min s (S_n (φ m))
      have hs_cl_tend : Tendsto s_cl atTop (𝓝 s) := by
        have ht := (tendsto_const_nhds (x := s)).min hS_tend
        rwa [min_eq_left hs.2] at ht
      have hmem_m : ∀ m : ℕ, Φ_8 (s_cl m) (z_init_n (φ m)) ∈ K_8 := fun m =>
        hΦ_in_K8 (φ m) (s_cl m)
          ⟨le_min hs.1 (le_trans (hsmid_nn (φ m)) (hsmid_le (φ m))), min_le_right _ _⟩
      have hΦ_t : Tendsto (fun m => Φ_8 (s_cl m) (z_init_n (φ m))) atTop
          (𝓝 (Φ_8 s z_init_lim)) :=
        hΦ_8_cd.continuous.tendsto _ |>.comp (hs_cl_tend.prodMk_nhds hz_init_tend)
      exact hK_8_cpt.isClosed.mem_of_tendsto hΦ_t (Eventually.of_forall hmem_m)
    have hγ_lim_0 : γ_lim 0 = spacetimePoint4 0 (γ u₁) := by
      dsimp [γ_lim, z_init_lim]; rw [hΦ_8_zero, unpackX44_pack44]
    have hv_lim_0 : v_lim 0 = v_lim0 := by
      dsimp [v_lim, z_init_lim]; rw [hΦ_8_zero, unpackV44_pack44]
    have hγ_lim_Q : ∀ s ∈ Icc 0 S_lim, γ_lim s ∈ stationaryCylinder4 S.Q := by
      intro s hs
      rcases hΦ_lim_K8 s hs with ⟨p8, hmem, heq⟩
      show spatialProj4 (unpackX44 (Φ_8 s z_init_lim)) ∈ S.Q
      rw [← heq]; dsimp [mk8]; rw [unpackX44_pack44, spatialProj4_spacetimePoint4]
      exact hK_q0_sub_Q hmem.1.2
    have hγ_lim_ode : ∀ s ∈ Icc 0 S_lim,
        (∀ μ : Fin 4, HasDerivAt (fun r => γ_lim r μ) (v_lim s μ) s) ∧
        (∀ μ : Fin 4,
          HasDerivAt (fun r => v_lim r μ) (euclidGeodAccelVec4 S.g (γ_lim s) (v_lim s) μ) s) := by
      intro s hs
      have hs_V1 : Φ_8 s z_init_lim ∈ V₁_8 := hK8_V₁8 (hΦ_lim_K8 s hs)
      refine ⟨fun μ => ?_, fun μ => ?_⟩
      · have hd := hΦ_8_ode s z_init_lim ⟨μ.1, by omega⟩
        rw [hF_cut_8_eq _ hs_V1] at hd
        simpa [γ_lim, v_lim, unpackX44, unpackV44, euclidGeodVec8, pack44, μ.2] using hd
      · have hd := hΦ_8_ode s z_init_lim ⟨μ.1 + 4, by omega⟩
        rw [hF_cut_8_eq _ hs_V1] at hd
        have hnot : ¬ (μ.1 + 4 < 4) := by omega
        simpa [γ_lim, v_lim, unpackX44, unpackV44, euclidGeodVec8, pack44, hnot] using hd
    have hpt_an_tend : Tendsto (fun m => spacetimePoint4 0 (γ (a_n (φ m))))
        atTop (𝓝 (spacetimePoint4 0 (γ u₁))) :=
      contDiff_spacetimePoint4.continuous.tendsto _ |>.comp
        (tendsto_const_nhds.prodMk_nhds hγ_an_tend)
    have hu₁_Ω : spacetimePoint4 0 (γ u₁) ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
        (S.Q_sub_Ω₃ (hBz_erg (z_c u₁) (hz_Bz u₁ (hIcc_exc_sub
          ⟨le_refl u₁, le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2)⟩))).1)
    have hg_an_tend : ∀ μ ν : Fin 4,
        Tendsto (fun m => S.g (spacetimePoint4 0 (γ (a_n (φ m)))) μ ν)
          atTop (𝓝 (S.g (spacetimePoint4 0 (γ u₁)) μ ν)) := fun μ ν =>
      ((S.vacuum.smooth μ ν).continuousOn.continuousAt
        ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hu₁_Ω)).tendsto.comp hpt_an_tend
    have hnull_lim0 : quadForm4 (S.g (γ_lim 0)) (v_lim 0) = 0 := by
      rw [hγ_lim_0, hv_lim_0]
      have ht : Tendsto
          (fun m => quadForm4 (S.g (spacetimePoint4 0 (γ (a_n (φ m))))) (v_init_n (φ m)))
          atTop (𝓝 (quadForm4 (S.g (spacetimePoint4 0 (γ u₁))) v_lim0)) := by
        unfold quadForm4 bilinForm4
        exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
          (((continuous_apply μ).tendsto _ |>.comp hv_tend).mul (hg_an_tend μ ν)).mul
            ((continuous_apply ν).tendsto _ |>.comp hv_tend)
      exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun m => hv_null0 (φ m)))
        tendsto_const_nhds
    have horth_lim0 : bilinForm4 (S.g (γ_lim 0)) (stationaryVec4 (γ_lim 0)) (v_lim 0) = 0 := by
      rw [hγ_lim_0, hv_lim_0]
      have ht : Tendsto
          (fun m => bilinForm4 (S.g (spacetimePoint4 0 (γ (a_n (φ m)))))
            (stationaryVec4 (spacetimePoint4 0 (γ (a_n (φ m))))) (v_init_n (φ m)))
          atTop (𝓝 (bilinForm4 (S.g (spacetimePoint4 0 (γ u₁)))
            (stationaryVec4 (spacetimePoint4 0 (γ u₁))) v_lim0)) := by
        unfold bilinForm4 stationaryVec4
        exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
          ((tendsto_const_nhds (x := basisVec4 0 μ)).mul (hg_an_tend μ ν)).mul
            ((continuous_apply ν).tendsto _ |>.comp hv_tend)
      exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun m => hv_orth0 (φ m)))
        tendsto_const_nhds
    have hconstr_lim := euclidGeod_preserves_constraints4 S
      (a := 0) (b := S_lim) (s₀ := 0) ⟨le_refl 0, hSlim_nn⟩
      (fun s hs => S.Q_sub_Ω₃ (hγ_lim_Q s hs))
      (fun s hs => (hγ_lim_ode s hs).1)
      (fun s hs => (hγ_lim_ode s hs).2)
      (by rw [hv_lim_0]; exact hlim_mem.1.1)
      hnull_lim0 horth_lim0
    have hgeod_lim : IsEuclidUnitTOrthNullGeodOn4 S 0 S_lim γ_lim v_lim :=
      { le_endpoints := hSlim_nn
        in_exterior := hγ_lim_Q
        deriv_pos := fun s hs => (hγ_lim_ode s hs).1
        deriv_vel := fun s hs => (hγ_lim_ode s hs).2
        unit_speed := fun s hs => (hconstr_lim s hs).1
        null_vel := fun s hs => (hconstr_lim s hs).2.1
        orth_T := fun s hs => (hconstr_lim s hs).2.2 }
    have hsp_cont : Continuous (fun w : Fin 8 → ℝ => spatialProj4 (unpackX44 w)) :=
      (continuous_pi fun i : Fin 3 => continuous_apply i.succ).comp contDiff_unpackX44.continuous
    have hsp_lim0 : spatialProj4 (γ_lim 0) = γ u₁ := by
      rw [hγ_lim_0, spatialProj4_spacetimePoint4]
    have hsp_limS : spatialProj4 (γ_lim S_lim) = γ u₂ := by
      have ht1 : Tendsto
          (fun m => spatialProj4 (unpackX44 (Φ_8 (S_n (φ m)) (z_init_n (φ m)))))
          atTop (𝓝 (spatialProj4 (γ_lim S_lim))) :=
        (hsp_cont.comp hΦ_8_cd.continuous).tendsto _ |>.comp
          (hS_tend.prodMk_nhds hz_init_tend)
      exact tendsto_nhds_unique
        (ht1.congr' (Eventually.of_forall fun m => hΦ_end (φ m))) hγ_bn_tend
    have hsp_lim_mid : spatialProj4 (γ_lim s_mid) = γ u₀ := by
      have ht1 : Tendsto
          (fun m => spatialProj4 (unpackX44 (Φ_8 (s_mid_n (φ m)) (z_init_n (φ m)))))
          atTop (𝓝 (spatialProj4 (γ_lim s_mid))) :=
        (hsp_cont.comp hΦ_8_cd.continuous).tendsto _ |>.comp
          (hsmid_tend.prodMk_nhds hz_init_tend)
      exact tendsto_nhds_unique
        (ht1.congr' (Eventually.of_forall fun m => hΦ_mid (φ m))) tendsto_const_nhds
    have hγu1_H : γ u₁ ∈ H := by
      have hfr : γ u₁ ∈ frontier H :=
        hBz_graph (z_c u₁)
          (hz_Bz u₁ (hIcc_exc_sub ⟨le_refl u₁, le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2)⟩))
          (by dsimp [z_c]; linarith [hg_u1_zero])
      rw [← hfam.H_compact.isClosed.closure_eq]; exact hfr.1
    have hγu2_H : γ u₂ ∈ H := by
      have hfr : γ u₂ ∈ frontier H :=
        hBz_graph (z_c u₂)
          (hz_Bz u₂ (hIcc_exc_sub ⟨le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2), le_refl u₂⟩))
          (by dsimp [z_c]; linarith [hg_u2_zero])
      rw [← hfam.H_compact.isClosed.closure_eq]; exact hfr.1
    have hγu0_H : γ u₀ ∈ H := by
      rw [← hsp_lim_mid]
      exact hfam.H_short_null_convex hgeod_lim (by linarith [hSlim_le, hε₀])
        (by rw [hsp_lim0]; exact hγu1_H)
        (by rw [hsp_limS]; exact hγu2_H)
        s_mid hsmid_Icc
    have hγu0_ext : γ u₀ ∈ extDomain3 S P H :=
      hBz_under (z_c u₀)
        (hz_Bz u₀ (hIcc_exc_sub ⟨le_of_lt hu₁_lt_u0, le_of_lt hu0_lt_u2⟩))
        hu₀_lt
    exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (γ u₀) hγu0_H hγu0_ext
  exact ⟨r_conv, hr_conv_pos, hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂, hconv_geod⟩

set_option maxHeartbeats 800000 in
/-- **Radu Lemma 4.6** (`arXiv:2609.23872v3`, `(4.43)–(4.51)`, pages 40–41):
Near any point `q₀ ∈ Σ ⊆ frontier H ∩ S.openErgoregion3` of a one-sided semiconvex boundary graph
`hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v`, there exist:
* an open neighborhood `U_fl ⊆ S.openErgoregion3 \ closure P.C_minus` of `q₀`, a smooth
  `h`-timelike vector field `Z₃_tilde` and `ρ_tilde = √(-h(Z₃_tilde, Z₃_tilde)) > 0` on `U_fl`
  agreeing with `(Z₃, ρ)` on `U_-`,
* an orthogonal `2 × 2` rotation `R₂` (`R₂ᵀ R₂ = 1`), phase-shift constants `(α_y, α_s)`, and a
  smooth flow diffeomorphism `Ψ_flow : B_z → U_fl` (`Ψ_flow 0 = q₀`, `∂_ϕ Ψ_flow = Z₃_tilde`,
  `T_0 {ϕ = 0} = (Z₃_tilde q₀)^⊥_{h(q₀)}`), in which `v_S y = v (R₂ ![0, y])`,
  `{z ∈ B_z | z 2 < v_S (z 1)}` maps into `extDomain3 S P H`, and `{z ∈ B_z | z 2 = v_S (z 1)}`
  maps into `frontier H`,
* smooth `2D` optical metric data `(ρ_sq, β_fl, q_opt)` on `U₂ = (-r_y, r_y) × (-r_s, r_s)` such
  that `pullbackMetric3 h Ψ_flow` and its Christoffel symbols coincide with
  `opticalWarpedMetric3 ρ_sq β_fl q_opt` and `∂_0 (β_fl 1) = ∂_1 (β_fl 0)` on `{z 2 ≤ v_S (z 1)}`,
* and a radius `r_conv > 0` on which `C = {p | v_S (p 0) ≤ p 1}` is `q_opt`-geodesically convex
  for all short `q_opt`-geodesic chords (`euclidNorm2 (vc u) ≤ 4 * r_conv`). -/
theorem one_sided_graph_optical_flow_chart_and_convexity4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v) :
    let h := quotientMetric3 S
    ∃ (U_fl : Set Vec3) (Z₃_tilde : VecField3) (ρ_tilde : Vec3 → ℝ)
      (R₂ : Matrix (Fin 2) (Fin 2) ℝ) (α_y α_s δ_ϕ r_y r_s r_conv : ℝ)
      (Ψ_flow Ψ_flow_inv : Vec3 → Vec3) (v_S : ℝ → ℝ)
      (ρ_sq : Vec2 → ℝ) (β_fl : Fin 2 → Vec2 → ℝ) (q_opt : Sym2Field2),
      let B_z : Set Vec3 :=
        {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
      let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
      IsOpen U_fl ∧ q₀ ∈ U_fl ∧ U_fl ⊆ S.openErgoregion3 \ closure P.C_minus ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) U_fl) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde U_fl ∧
      (∀ q ∈ U_fl, 0 < ρ_tilde q ∧ quadForm3 (h q) (Z₃_tilde q) = -(ρ_tilde q) ^ 2) ∧
      R₂.transpose * R₂ = 1 ∧
      0 < δ_ϕ ∧ 0 < r_y ∧ 0 < r_s ∧ 0 < r_conv ∧
      r_conv < r_y ∧ r_conv < r_s ∧
      euclidClosedBall2 0 r_conv ⊆ U₂ ∧
      (∀ y : ℝ, v_S y = v (R₂.mulVec ![0, y])) ∧
      v_S 0 = 0 ∧
      (∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2 ∧ R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x) ∧
      (∀ y₁ ∈ Ioo (-r_y) r_y, ∀ y₂ ∈ Ioo (-r_y) r_y, |v_S y₂ - v_S y₁| ≤ K_lip * |y₂ - y₁|) ∧
      ConvexOn ℝ (Ioo (-r_y) r_y) (fun y => v_S y + C' * y ^ 2) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_flow_inv q i) U_fl) ∧
      MapsTo Ψ_flow B_z U_fl ∧ MapsTo Ψ_flow_inv U_fl B_z ∧
      (∀ z ∈ B_z, Ψ_flow_inv (Ψ_flow z) = z) ∧
      (∀ q ∈ U_fl, Ψ_flow (Ψ_flow_inv q) = q) ∧
      (∀ z ∈ B_z, IsUnit (jacMatrix3 Ψ_flow z).det) ∧
      Ψ_flow 0 = q₀ ∧ Ψ_flow_inv q₀ = 0 ∧
      (∀ z ∈ B_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i) ∧
      (jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0] =
        L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0) + α_y • Z₃_tilde q₀ ∧
      (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1] =
        L.mulVec ![0, 0, 1] + α_s • Z₃_tilde q₀ ∧
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) = 0 ∧
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) = 0 ∧
      (∀ z ∈ B_z, z 2 < v_S (z 1) →
        Ψ_flow z ∈ extDomain3 S P H ∧
        Z₃_tilde (Ψ_flow z) = spatialProj4 (Z (spacetimePoint4 0 (Ψ_flow z)))) ∧
      (∀ z ∈ B_z, z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H) ∧
      ((∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
          (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) →
        (∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2)) ∧
        (∀ z ∈ B_z, (Ψ_flow z ∈ frontier H ↔ z 2 = v_S (z 1)))) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        dirDeriv3 ρ_tilde (Ψ_flow z) (Z₃_tilde (Ψ_flow z)) = 0 ∧
        ∀ u : Vec3,
          covDerivAlongVec3 h u Z₃_tilde (Ψ_flow z) =
            (dirDeriv3 ρ_tilde (Ψ_flow z) u / ρ_tilde (Ψ_flow z)) • Z₃_tilde (Ψ_flow z) -
            (bilinForm3 (h (Ψ_flow z)) u (Z₃_tilde (Ψ_flow z)) / ρ_tilde (Ψ_flow z)) •
              gradVec3 h ρ_tilde (Ψ_flow z)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ ∧
      (∀ p ∈ U₂, 0 < ρ_sq p) ∧
      (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂) ∧
      β_fl 0 0 = 0 ∧ β_fl 1 0 = 0 ∧
      (∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂) ∧
      (∀ p ∈ U₂, (q_opt p).IsSymm) ∧
      (∀ p ∈ U₂, IsUnit (q_opt p).det) ∧
      (∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        pullbackMetric3 h Ψ_flow z = opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 h Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) ∧
      (∀ (c vc ac : ℝ → Vec2),
        ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => c r a) (vc u a) u) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
          HasDerivAt (fun r => vc r a) (ac u a) u) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
          ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
            christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) →
        (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv) →
        v_S (c 0 0) ≤ c 0 1 →
        v_S (c 1 0) ≤ c 1 1 →
        ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1) := by
  intro h
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hgΩ.lorentzian y hy).det_neg
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  obtain ⟨hρ_cd_Wp, hρ_props_Wp, hcovZ_Wp, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  have hZ₃_kill_W : IsKillingField3 Z₃ h (extDomain3 S P H) :=
    isKillingField3_spatialProj_of_commuting_killing4 S hadm.W_open
      (hadm.W_sub_Q.trans S.Q_sub_Ω₃) hpflow.killing hpflow.commutes_stationary
  obtain ⟨ρ₁, δ₁, J_tilde, hρ₁_pos, hρ₁_lt, hδ₁_pos, hδ₁_lt, hv_le_δ₁,
    hJt1_cd, hJt2_cd, _, hJt_eq⟩ := exists_kostant_s_transport_extension4 hfam hbox
  let e_L := linearChartHomeomorph3 q₀ L hbox.det_unit
  let x_coord : Vec3 → Vec2 := fun q => projVec2 (L⁻¹.mulVec (q - q₀))
  let s_coord : Vec3 → ℝ := fun q => (L⁻¹.mulVec (q - q₀)) 2
  have hx_coord_cd : ContDiff ℝ (⊤ : ℕ∞) x_coord := by
    refine contDiff_pi.mpr fun a => ?_
    have hfn : (fun q : Vec3 => x_coord q a) =
        fun q : Vec3 => ∑ j : Fin 3, L⁻¹ a.castSucc j * (coordCLM3 j q - q₀ j) := by
      ext q; fin_cases a <;> simp [x_coord, projVec2, Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul ((coordCLM3 j).contDiff.sub contDiff_const)
  have hs_coord_cd : ContDiff ℝ (⊤ : ℕ∞) s_coord := by
    have hfn : s_coord = fun q : Vec3 => ∑ j : Fin 3, L⁻¹ 2 j * (coordCLM3 j q - q₀ j) := by
      ext q; simp [s_coord, Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul ((coordCLM3 j).contDiff.sub contDiff_const)
  have hxs_inv : ∀ q : Vec3, q₀ + L.mulVec (splitVec3 (x_coord q) (s_coord q)) = q := by
    intro q
    dsimp [x_coord, s_coord]
    rw [splitVec3_projVec2]
    exact e_L.right_inv q
  have hxs_chart : ∀ (x : Vec2) (s : ℝ),
      x_coord (q₀ + L.mulVec (splitVec3 x s)) = x ∧
      s_coord (q₀ + L.mulVec (splitVec3 x s)) = s := by
    intro x s
    have h1 : L⁻¹.mulVec ((q₀ + L.mulVec (splitVec3 x s)) - q₀) = splitVec3 x s :=
      e_L.left_inv (splitVec3 x s)
    dsimp [x_coord, s_coord]; rw [h1]
    exact ⟨projVec2_splitVec3 x s, rfl⟩
  let W_raw : Set Vec3 :=
    {q : Vec3 | x_coord q ∈ euclidBall2 0 ρ₁ ∧ s_coord q ∈ Ioo (-δ₁) δ₁}
  have hW_raw_open : IsOpen W_raw :=
    ((isOpen_euclidBall2 0 ρ₁).preimage hx_coord_cd.continuous).inter
      (isOpen_Ioo.preimage hs_coord_cd.continuous)
  have hq₀_Wraw : q₀ ∈ W_raw := by
    have h0 : q₀ = q₀ + L.mulVec (splitVec3 0 0) := by
      rw [splitVec3_zero, Matrix.mulVec_zero, add_zero]
    have hc := hxs_chart 0 0
    rw [← h0] at hc
    refine ⟨?_, ?_⟩
    · rw [hc.1]; exact ⟨hρ₁_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hρ₁_pos⟩
    · rw [hc.2]; exact ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩
  have hW_raw_erg : W_raw ⊆ S.openErgoregion3 \ closure P.C_minus := by
    intro q ⟨hx, hs⟩
    rw [← hxs_inv q]
    refine hbox.box_in_erg (x_coord q) ?_ (s_coord q)
      ⟨lt_trans (neg_lt_neg hδ₁_lt) hs.1, lt_trans hs.2 hδ₁_lt⟩
    rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
    rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
    linarith
  let J_ext : Vec3 → KillJet4 := fun q => J_tilde (x_coord q) (s_coord q)
  let Z₃_tilde : VecField3 :=
    fun q => spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 q) (J_ext q))
  have hZ₃_tilde_cd_raw : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) W_raw := by
    intro i
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (x_coord q, s_coord q)) W_raw :=
      (hx_coord_cd.prodMk hs_coord_cd).contDiffOn
    have hmaps_arg : MapsTo (fun q => (x_coord q, s_coord q)) W_raw
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := fun _ hq => hq
    have hJ1_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (J_ext q).1 b) W_raw :=
      fun b => (hJt1_cd b).comp harg hmaps_arg
    have hpt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) W_raw :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hmaps_Ω : MapsTo (spacetimePoint4 0) W_raw (stationaryCylinder4 S.Ω₃) :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr
        (S.Q_sub_Ω₃ (hW_raw_erg hq).1.1)
    have hginv_cd : ∀ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (S.g (spacetimePoint4 0 q))⁻¹ i.succ ν) W_raw := by
      intro ν q hq
      have hy : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω hq
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ i.succ ν) (spacetimePoint4 0 q) :=
        contDiffAt_matrix_inv_entry4
          (fun a b => (hgΩ.smooth a b).contDiffAt (hUΩ_open.mem_nhds hy))
          (hdet_ne_Ω _ hy) i.succ ν
      exact (h1.comp q (hpt_cd.contDiffAt (hW_raw_open.mem_nhds hq))).contDiffWithinAt
    dsimp [Z₃_tilde, spatialProj4, vecFromKillJet4]
    exact ContDiffOn.sum fun ν _ => (hginv_cd ν).mul (hJ1_cd ν)
  have hZ₃_tilde_eq_under : ∀ q ∈ W_raw, s_coord q < v (x_coord q) →
      q ∈ extDomain3 S P H ∧ Z₃_tilde q = Z₃ q := by
    intro q ⟨hx, hs⟩ hlt
    have hq_ext : q ∈ extDomain3 S P H := by
      rw [← hxs_inv q]
      exact hbox.under_in_ext (x_coord q)
        (by rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
            rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith)
        (s_coord q) ⟨lt_trans (neg_lt_neg hδ₁_lt) hs.1, lt_trans hs.2 hδ₁_lt⟩ hlt
    refine ⟨hq_ext, ?_⟩
    have hJ : J_ext q = killingJetSlice3 S Z q := by
      dsimp [J_ext]
      rw [hJt_eq (x_coord q) hx (s_coord q) ⟨hs.1, hlt⟩, hxs_inv q]
    dsimp [Z₃_tilde, Z₃]
    rw [hJ]; unfold killingJetSlice3
    have hy : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr
        (S.Q_sub_Ω₃ (hW_raw_erg ⟨hx, hs⟩).1.1)
    rw [vecFromKillJet4_killingJet4 S.g Z (isUnit_iff_ne_zero.mpr (hdet_ne_Ω _ hy))]
  have hZ_q0_timelike : quadForm3 (h q₀) (Z₃_tilde q₀) < 0 := by
    obtain ⟨O_b, _, c_b, _, hOb_open, hq0_Ob_sub, _, hOb_sdiff, _, hc_b_pos, _, hOb_bds, _, _, _⟩ :=
      maximal_ext_boundary_jet_limit hε₀ hfam isCompact_singleton (Set.singleton_subset_iff.mpr hq₀)
    have hq0_Ob : q₀ ∈ O_b := hq0_Ob_sub (Set.mem_singleton q₀)
    let q_seq : ℕ → Vec3 := fun n =>
      q₀ + L.mulVec (splitVec3 0 (-(δ₁ / ((n : ℝ) + 2))))
    have hq_seq_tend : Tendsto q_seq atTop (𝓝 q₀) := by
      have h0 : Tendsto (fun n : ℕ => -(δ₁ / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := δ₁)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg
      have hsp : Tendsto (fun n : ℕ => splitVec3 0 (-(δ₁ / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
        rw [← splitVec3_zero]
        exact continuous_splitVec3.tendsto (0, 0) |>.comp (tendsto_const_nhds.prodMk_nhds h0)
      have hch := e_L.continuous.tendsto 0 |>.comp hsp
      have he0 : e_L 0 = q₀ := by show q₀ + L.mulVec 0 = q₀; rw [Matrix.mulVec_zero, add_zero]
      rwa [he0] at hch
    have hq_seq_Ob : ∀ᶠ n : ℕ in atTop, q_seq n ∈ O_b :=
      hq_seq_tend.eventually (hOb_open.mem_nhds hq0_Ob)
    have hquad_cont : ContinuousOn (fun q => quadForm3 (h q) (Z₃_tilde q)) W_raw := by
      unfold quadForm3 bilinForm3
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hh_ij : ContinuousOn (fun q => h q i j) W_raw :=
        (hh_cd_Ω i j).continuousOn.mono fun q hq => S.Q_sub_Ω₃ (hW_raw_erg hq).1.1
      exact (((hZ₃_tilde_cd_raw i).continuousOn).mul hh_ij).mul ((hZ₃_tilde_cd_raw j).continuousOn)
    have hquad_tend : Tendsto (fun n => quadForm3 (h (q_seq n)) (Z₃_tilde (q_seq n))) atTop
        (𝓝 (quadForm3 (h q₀) (Z₃_tilde q₀))) :=
      (hquad_cont.continuousAt (hW_raw_open.mem_nhds hq₀_Wraw)).tendsto.comp hq_seq_tend
    have hle_neg : ∀ᶠ n : ℕ in atTop,
        quadForm3 (h (q_seq n)) (Z₃_tilde (q_seq n)) ≤ -(c_b ^ 2) := by
      filter_upwards [hq_seq_Ob] with n hn_Ob
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsn_neg : -(δ₁ / ((n : ℝ) + 2)) < 0 := neg_neg_of_pos (div_pos hδ₁_pos hden)
      have hsn_gt : -δ₁ < -(δ₁ / ((n : ℝ) + 2)) := by
        have : δ₁ / ((n : ℝ) + 2) < δ₁ := by
          rw [div_lt_iff₀ hden]; nlinarith [hδ₁_pos, Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hqn_Wraw : q_seq n ∈ W_raw := by
        have hc := hxs_chart 0 (-(δ₁ / ((n : ℝ) + 2)))
        refine ⟨?_, ?_⟩
        · dsimp [q_seq]; rw [hc.1]
          exact ⟨hρ₁_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hρ₁_pos⟩
        · dsimp [q_seq]; rw [hc.2]; exact ⟨hsn_gt, lt_trans hsn_neg hδ₁_pos⟩
      have hlt_v0 : s_coord (q_seq n) < v (x_coord (q_seq n)) := by
        have hc := hxs_chart 0 (-(δ₁ / ((n : ℝ) + 2)))
        dsimp [q_seq]; rw [hc.1, hc.2, hbox.v_zero]; exact hsn_neg
      obtain ⟨hqn_ext, hZ_eq⟩ := hZ₃_tilde_eq_under (q_seq n) hqn_Wraw hlt_v0
      have hqn_erg : q_seq n ∈ S.openErgoregion3 := (hW_raw_erg hqn_Wraw).1
      have hqn_Ob_sdiff : q_seq n ∈ O_b \ H := by
        rw [hOb_sdiff]; exact ⟨hn_Ob, hqn_ext⟩
      have hc_le : c_b ≤ ρ (q_seq n) := (hOb_bds (q_seq n) hqn_Ob_sdiff).2.2.2.2.2.2.1
      have hc2_le : c_b ^ 2 ≤ (ρ (q_seq n)) ^ 2 :=
        sq_le_sq' (by linarith [hc_b_pos, hc_le]) hc_le
      rw [hZ_eq, (hρ_props_Wp (q_seq n) ⟨hqn_ext, hqn_erg⟩).2.1]
      linarith
    have hlim_le : quadForm3 (h q₀) (Z₃_tilde q₀) ≤ -(c_b ^ 2) :=
      le_of_tendsto hquad_tend hle_neg
    have hc2_pos : 0 < c_b ^ 2 := sq_pos_of_pos hc_b_pos
    linarith
  let W₁ : Set Vec3 := {q ∈ W_raw | quadForm3 (h q) (Z₃_tilde q) < 0}
  have hW₁_open : IsOpen W₁ := by
    have hquad_cont : ContinuousOn (fun q => quadForm3 (h q) (Z₃_tilde q)) W_raw := by
      unfold quadForm3 bilinForm3
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hh_ij : ContinuousOn (fun q => h q i j) W_raw :=
        (hh_cd_Ω i j).continuousOn.mono fun q hq => S.Q_sub_Ω₃ (hW_raw_erg hq).1.1
      exact (((hZ₃_tilde_cd_raw i).continuousOn).mul hh_ij).mul ((hZ₃_tilde_cd_raw j).continuousOn)
    exact hquad_cont.isOpen_inter_preimage hW_raw_open (isOpen_lt continuous_id continuous_const)
  have hq₀_W₁ : q₀ ∈ W₁ := ⟨hq₀_Wraw, hZ_q0_timelike⟩
  let ρ_tilde : Vec3 → ℝ := fun q => Real.sqrt (-quadForm3 (h q) (Z₃_tilde q))
  have hρ_tilde_cd_W₁ : ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde W₁ := by
    intro q hq
    have hneg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -quadForm3 (h y) (Z₃_tilde y)) W₁ := by
      unfold quadForm3 bilinForm3
      refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).neg
      have hh_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y i j) W₁ :=
        (hh_cd_Ω i j).mono fun y hy => S.Q_sub_Ω₃ (hW_raw_erg hy.1).1.1
      exact (((hZ₃_tilde_cd_raw i).mono inter_subset_left).mul hh_ij).mul
        ((hZ₃_tilde_cd_raw j).mono inter_subset_left)
    have hpos : 0 < -quadForm3 (h q) (Z₃_tilde q) := neg_pos.mpr hq.2
    exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp q
      (hneg_cd.contDiffAt (hW₁_open.mem_nhds hq))).contDiffWithinAt
  have hρ_tilde_props_W₁ : ∀ q ∈ W₁,
      0 < ρ_tilde q ∧ quadForm3 (h q) (Z₃_tilde q) = -(ρ_tilde q) ^ 2 := by
    intro q hq
    have hpos : 0 < -quadForm3 (h q) (Z₃_tilde q) := neg_pos.mpr hq.2
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    dsimp [ρ_tilde]; rw [Real.sq_sqrt (le_of_lt hpos), neg_neg]
  have hZ₃_cd_W₁ : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_tilde W₁ :=
    contDiffOn_pi.mpr fun i => (hZ₃_tilde_cd_raw i).mono inter_subset_left
  obtain ⟨r_fl, ε_fl, ψ_fl, hr_fl_pos, hε_fl_pos, hball_fl_sub, hψ_fl_cd, hψ_fl_zero, hψ_fl_ode⟩ :=
    exists_smooth_ode_flow hW₁_open hZ₃_cd_W₁ q₀ hq₀_W₁
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hv_cont_B : ContinuousOn v (euclidBall2 0 ρ_x) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (2 * K_lip), div_pos hε (by linarith [hbox.K_pos]), fun y hy hxy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hbox.v_lip x hx y hy
    have h2 : euclidNorm2 (y - x) ≤ 2 * dist y x := by
      have hsq := euclidSq2_le_two_mul_norm_sq (y - x)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [← sq_euclidNorm2, Real.sqrt_sq (euclidNorm2_nonneg _)] at hrt
      have hr2 : Real.sqrt (2 * ‖y - x‖ ^ 2) ≤ 2 * ‖y - x‖ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖y - x‖)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y - x‖])
      simpa [dist_eq_norm] using hrt.trans hr2
    have h3 : K_lip * euclidNorm2 (y - x) < K_lip * (2 * (ε / (2 * K_lip))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 (by linarith [hxy])) hbox.K_pos
    have h4 : K_lip * (2 * (ε / (2 * K_lip))) = ε := by
      field_simp [ne_of_gt hbox.K_pos]
    linarith
  have hflow_under_inv : ∀ p ∈ Metric.ball q₀ r_fl,
      s_coord p < v (x_coord p) →
      ∀ τ ∈ Ioo (-ε_fl) ε_fl,
        s_coord (ψ_fl p τ) < v (x_coord (ψ_fl p τ)) ∧
        ψ_fl p τ = spatialProj4 (Φ τ (spacetimePoint4 0 p)) := by
    intro p hp hp_lt τ hτ
    have hp_W₁ : p ∈ W₁ := hball_fl_sub hp
    have hp_ext : p ∈ extDomain3 S P H := (hZ₃_tilde_eq_under p hp_W₁.1 hp_lt).1
    have hp_cyl : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hp_ext
    let η_true : ℝ → Vec3 := fun u => spatialProj4 (Φ u (spacetimePoint4 0 p))
    have hη_true_ext : ∀ u : ℝ, η_true u ∈ extDomain3 S P H :=
      fun u => hpflow.flow_maps u (spacetimePoint4 0 p) hp_cyl
    obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
    have hη_true_hd : ∀ u : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun r => η_true r i) (Z₃ (η_true u) i) u := by
      intro u i
      have hd4 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hadm.W_open)
        hp_cyl u i.succ
      have hΦ_eta : Φ u (spacetimePoint4 0 p) =
          spacetimePoint4 (Φ u (spacetimePoint4 0 p) 0) (η_true u) :=
        (spacetimePoint4_eta _).symm
      have hZ_eq : Z (Φ u (spacetimePoint4 0 p)) i.succ = Z₃ (η_true u) i := by
        dsimp [Z₃, spatialProj4]
        conv_lhs => rw [hΦ_eta, hZ_stat (η_true u) (hη_true_ext u)]
      rwa [hZ_eq] at hd4
    let g_gap : ℝ → ℝ := fun r =>
      s_coord (ψ_fl p (r * τ)) - v (x_coord (ψ_fl p (r * τ)))
    have hrτ_mem : ∀ r ∈ Icc (0 : ℝ) 1, r * τ ∈ Ioo (-ε_fl) ε_fl := by
      intro r hr
      exact ⟨by nlinarith [hτ.1, hτ.2, hr.1, hr.2, hε_fl_pos],
             by nlinarith [hτ.1, hτ.2, hr.1, hr.2, hε_fl_pos]⟩
    have hψ_cont_r : ContinuousOn (fun r => ψ_fl p (r * τ)) (Icc 0 1) := by
      have hc : ContinuousOn (fun r : ℝ => (p, r * τ)) (Icc 0 1) :=
        continuousOn_const.prodMk (continuous_id.mul continuous_const).continuousOn
      exact hψ_fl_cd.continuousOn.comp hc fun r hr => ⟨hp, hrτ_mem r hr⟩
    have hgap_cont : ContinuousOn g_gap (Icc 0 1) := by
      have hs_c : ContinuousOn (fun r => s_coord (ψ_fl p (r * τ))) (Icc 0 1) :=
        hs_coord_cd.continuous.comp_continuousOn hψ_cont_r
      have hx_c : ContinuousOn (fun r => x_coord (ψ_fl p (r * τ))) (Icc 0 1) :=
        hx_coord_cd.continuous.comp_continuousOn hψ_cont_r
      have hmaps_x : MapsTo (fun r => x_coord (ψ_fl p (r * τ))) (Icc 0 1) (euclidBall2 0 ρ_x) := by
        intro r hr
        have hw : ψ_fl p (r * τ) ∈ W₁ := (hψ_fl_ode p hp (r * τ) (hrτ_mem r hr)).1
        have hx1 := hw.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
        linarith
      exact hs_c.sub (hv_cont_B.comp hx_c hmaps_x)
    have hagrees_until : ∀ r₁ ∈ Icc (0 : ℝ) 1,
        (∀ r ∈ Icc 0 r₁, g_gap r < 0) →
        ∀ r ∈ Icc 0 r₁, ψ_fl p (r * τ) = η_true (r * τ) := by
      intro r₁ hr₁ hneg_on
      have hZ₃_cd1 : ContDiffOn ℝ 1 Z₃ (extDomain3 S P H) :=
        (contDiffOn_pi.mpr hZ₃_kill_W.smooth).of_le (by simp)
      by_cases hτ0 : τ = 0
      · intro r _
        simp only [hτ0, mul_zero, hψ_fl_zero p hp, η_true,
          hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl, spatialProj4_spacetimePoint4]
      · rcases lt_or_gt_of_ne hτ0 with hτ_neg | hτ_pos
        · intro r hr
          have ha_le : r₁ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr₁.1 (le_of_lt hτ_neg)
          have hmem_Icc : ∀ u ∈ Icc (r₁ * τ) 0,
              u / τ ∈ Icc 0 r₁ ∧ (u / τ) * τ = u := by
            intro u hu
            refine ⟨⟨div_nonneg_of_nonpos hu.2 (le_of_lt hτ_neg), ?_⟩, div_mul_cancel₀ u hτ0⟩
            rw [div_le_iff_of_neg hτ_neg]; linarith [hu.1]
          have heq := ode_unique_on_Icc hadm.W_open hZ₃_cd1
            (γ₁ := ψ_fl p) (γ₂ := η_true) (a := r₁ * τ) (b := 0) (t₀ := 0)
            ⟨ha_le, le_refl 0⟩
            (fun u hu => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hw : ψ_fl p u ∈ W₁ := by
                rw [← hu_eq]; exact (hψ_fl_ode p hp _ (hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩)).1
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              exact (hZ₃_tilde_eq_under _ hw.1 hlt).1)
            (fun u _ => hη_true_ext u)
            (fun u hu i => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hu_Ioo : u ∈ Ioo (-ε_fl) ε_fl := by
                rw [← hu_eq]; exact hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩
              obtain ⟨hw, hhd⟩ := hψ_fl_ode p hp u hu_Ioo
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              have hZeq := (hZ₃_tilde_eq_under _ hw.1 hlt).2
              have hproj : HasDerivAt (fun w => ψ_fl p w i) (Z₃_tilde (ψ_fl p u) i) u :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
                  u hhd
              rwa [hZeq] at hproj)
            (fun u _ i => hη_true_hd u i)
            (by rw [hψ_fl_zero p hp]; dsimp [η_true]; rw [hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl]; rfl)
          exact heq (r * τ) ⟨mul_le_mul_of_nonpos_right hr.2 (le_of_lt hτ_neg),
                             mul_nonpos_of_nonneg_of_nonpos hr.1 (le_of_lt hτ_neg)⟩
        · intro r hr
          have hb_ge : 0 ≤ r₁ * τ := mul_nonneg hr₁.1 (le_of_lt hτ_pos)
          have hmem_Icc : ∀ u ∈ Icc 0 (r₁ * τ),
              u / τ ∈ Icc 0 r₁ ∧ (u / τ) * τ = u := by
            intro u hu
            refine ⟨⟨div_nonneg hu.1 (le_of_lt hτ_pos), ?_⟩, div_mul_cancel₀ u hτ0⟩
            rw [div_le_iff₀ hτ_pos]; linarith [hu.2]
          have heq := ode_unique_on_Icc hadm.W_open hZ₃_cd1
            (γ₁ := ψ_fl p) (γ₂ := η_true) (a := 0) (b := r₁ * τ) (t₀ := 0)
            ⟨le_refl 0, hb_ge⟩
            (fun u hu => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hw : ψ_fl p u ∈ W₁ := by
                rw [← hu_eq]; exact (hψ_fl_ode p hp _ (hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩)).1
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              exact (hZ₃_tilde_eq_under _ hw.1 hlt).1)
            (fun u _ => hη_true_ext u)
            (fun u hu i => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hu_Ioo : u ∈ Ioo (-ε_fl) ε_fl := by
                rw [← hu_eq]; exact hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩
              obtain ⟨hw, hhd⟩ := hψ_fl_ode p hp u hu_Ioo
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              have hZeq := (hZ₃_tilde_eq_under _ hw.1 hlt).2
              have hproj : HasDerivAt (fun w => ψ_fl p w i) (Z₃_tilde (ψ_fl p u) i) u :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
                  u hhd
              rwa [hZeq] at hproj)
            (fun u _ i => hη_true_hd u i)
            (by rw [hψ_fl_zero p hp]; dsimp [η_true]; rw [hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl]; rfl)
          exact heq (r * τ) ⟨mul_nonneg hr.1 (le_of_lt hτ_pos),
                             mul_le_mul_of_nonneg_right hr.2 (le_of_lt hτ_pos)⟩
    have hall_neg : ∀ r ∈ Icc (0 : ℝ) 1, g_gap r < 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨r₀, hr₀_Icc, hr₀_nn⟩ := hnot
      let F_nn : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | 0 ≤ g_gap r}
      have hF_closed : IsClosed F_nn :=
        hgap_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hF_ne : F_nn.Nonempty := ⟨r₀, hr₀_Icc, hr₀_nn⟩
      have hF_bdd : BddBelow F_nn := ⟨0, fun r hr => hr.1.1⟩
      let r_star : ℝ := sInf F_nn
      have hr_star_mem : r_star ∈ F_nn := hF_closed.csInf_mem hF_ne hF_bdd
      have hg0 : g_gap 0 < 0 := by
        dsimp [g_gap]; rw [zero_mul, hψ_fl_zero p hp]; linarith [hp_lt]
      have hr_star_pos : 0 < r_star := by
        refine lt_of_le_of_ne hr_star_mem.1.1 fun h0 => ?_
        have := hr_star_mem.2; rw [← h0] at this; linarith [hg0]
      let r_seq : ℕ → ℝ := fun n => r_star * (1 - 1 / ((n : ℝ) + 2))
      have hr_tend : Tendsto r_seq atTop (𝓝 r_star) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := r_star)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa [r_seq] using h2
      have hr_Icc_all : ∀ n : ℕ, r_seq n ∈ Icc (0 : ℝ) 1 ∧ r_seq n < r_star := by
        intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden
        have hfl : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hden]; linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨⟨mul_nonneg (le_of_lt hr_star_pos) (by linarith),
                le_trans (by dsimp [r_seq]; nlinarith [hr_star_pos, hfp]) hr_star_mem.1.2⟩,
               by dsimp [r_seq]; nlinarith [hr_star_pos, hfp]⟩
      have hgap_zero : g_gap r_star = 0 := by
        refine le_antisymm ?_ hr_star_mem.2
        have hseq_lt : ∀ n : ℕ, g_gap (r_seq n) < 0 := by
          intro n
          by_contra hge; push Not at hge
          have hle := csInf_le hF_bdd ⟨(hr_Icc_all n).1, hge⟩
          linarith [(hr_Icc_all n).2, hle]
        have hgtend : Tendsto (g_gap ∘ r_seq) atTop (𝓝 (g_gap r_star)) :=
          (hgap_cont.continuousWithinAt hr_star_mem.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall fun n => (hr_Icc_all n).1⟩)
        exact le_of_tendsto hgtend (Eventually.of_forall fun n => le_of_lt (hseq_lt n))
      have heq_star : ψ_fl p (r_star * τ) = η_true (r_star * τ) := by
        have heq_n : ∀ n : ℕ, ψ_fl p (r_seq n * τ) = η_true (r_seq n * τ) := by
          intro n
          refine hagrees_until (r_seq n) (hr_Icc_all n).1 (fun r hr => ?_) (r_seq n)
            ⟨(hr_Icc_all n).1.1, le_refl _⟩
          by_contra hge; push Not at hge
          have hle := csInf_le hF_bdd ⟨⟨hr.1, le_trans hr.2 (hr_Icc_all n).1.2⟩, hge⟩
          linarith [hr.2, (hr_Icc_all n).2, hle]
        have ht1 : Tendsto (fun n => ψ_fl p (r_seq n * τ)) atTop (𝓝 (ψ_fl p (r_star * τ))) :=
          (hψ_cont_r.continuousWithinAt hr_star_mem.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall fun n => (hr_Icc_all n).1⟩)
        have hη_cont : Continuous η_true :=
          continuous_pi fun i => Differentiable.continuous fun u => (hη_true_hd u i).differentiableAt
        have ht2 : Tendsto (fun n => η_true (r_seq n * τ)) atTop (𝓝 (η_true (r_star * τ))) :=
          (hη_cont.comp (continuous_id.mul continuous_const)).tendsto r_star |>.comp hr_tend
        exact tendsto_nhds_unique (ht1.congr' (Eventually.of_forall heq_n)) ht2
      have hq_star_H : ψ_fl p (r_star * τ) ∈ H := by
        have hw : ψ_fl p (r_star * τ) ∈ W₁ :=
          (hψ_fl_ode p hp _ (hrτ_mem r_star hr_star_mem.1)).1
        have hs_eq : s_coord (ψ_fl p (r_star * τ)) = v (x_coord (ψ_fl p (r_star * τ))) :=
          sub_eq_zero.mp hgap_zero
        have hx_ρ : x_coord (ψ_fl p (r_star * τ)) ∈ euclidBall2 0 ρ_x := by
          have hx1 := hw.1.1
          rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
          rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
        have hfr := hbox.graph_in_frontier _ hx_ρ
        rw [← hs_eq, hxs_inv] at hfr
        rw [← hH_closed.closure_eq]; exact hfr.1
      have hq_star_ext : ψ_fl p (r_star * τ) ∈ extDomain3 S P H := by
        rw [heq_star]; exact hη_true_ext (r_star * τ)
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hq_star_H hq_star_ext
    have h1 := hall_neg 1 ⟨zero_le_one, le_refl 1⟩
    have h2 := hagrees_until 1 ⟨zero_le_one, le_refl 1⟩ hall_neg 1 ⟨zero_le_one, le_refl 1⟩
    dsimp [g_gap] at h1
    rw [one_mul] at h1 h2
    exact ⟨by linarith, h2⟩
  obtain ⟨r_fl2, ε_fl2, hr_fl2_pos, hε_fl2_pos, hr_fl2_le, hε_fl2_le, hψ_maps_ball⟩ :
      ∃ r_fl2 ε_fl2 : ℝ, 0 < r_fl2 ∧ 0 < ε_fl2 ∧ r_fl2 ≤ r_fl ∧ ε_fl2 ≤ ε_fl ∧
        ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
          ψ_fl q τ ∈ Metric.ball q₀ r_fl := by
    have h0_mem : (q₀, (0 : ℝ)) ∈ Metric.ball q₀ r_fl ×ˢ Ioo (-ε_fl) ε_fl :=
      ⟨Metric.mem_ball_self hr_fl_pos, neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩
    have hca : ContinuousAt (uncurry ψ_fl) (q₀, 0) :=
      hψ_fl_cd.continuousOn.continuousAt
        ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have h0_val : uncurry ψ_fl (q₀, 0) = q₀ := hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)
    obtain ⟨δ_m, hδ_m_pos, hδ_m_ball⟩ := Metric.continuousAt_iff.mp hca (r_fl / 2) (half_pos hr_fl_pos)
    refine ⟨min (r_fl / 2) (δ_m / 2), min (ε_fl / 2) (δ_m / 2),
      lt_min (half_pos hr_fl_pos) (half_pos hδ_m_pos),
      lt_min (half_pos hε_fl_pos) (half_pos hδ_m_pos),
      le_trans (min_le_left _ _) (half_le_self (le_of_lt hr_fl_pos)),
      le_trans (min_le_left _ _) (half_le_self (le_of_lt hε_fl_pos)),
      fun q hq τ hτ => ?_⟩
    have hdist : dist (q, τ) (q₀, (0 : ℝ)) < δ_m := by
      rw [Prod.dist_eq]
      have h1 : dist q q₀ < δ_m / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _)
      have h2 : dist τ 0 < δ_m / 2 := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_right _ _)
      exact max_lt (by linarith) (by linarith)
    have hlt := hδ_m_ball hdist
    rw [h0_val] at hlt
    dsimp [uncurry] at hlt
    exact Metric.mem_ball.mpr (by linarith [hr_fl_pos])
  have hψ_inv_tau : ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
      ψ_fl (ψ_fl q τ) (-τ) = q := by
    intro q hq τ hτ
    have hq1 : q ∈ Metric.ball q₀ r_fl := Metric.ball_subset_ball hr_fl2_le hq
    have hqτ : ψ_fl q τ ∈ Metric.ball q₀ r_fl := hψ_maps_ball q hq τ hτ
    have hZ₃_cd1 : ContDiffOn ℝ 1 Z₃_tilde W₁ := hZ₃_cd_W₁.of_le (by simp)
    rcases le_total 0 τ with h0τ | hτ0
    · have heq := ode_unique_on_Icc hW₁_open hZ₃_cd1
        (γ₁ := fun u => ψ_fl (ψ_fl q τ) (u - τ)) (γ₂ := ψ_fl q)
        (a := 0) (b := τ) (t₀ := τ) ⟨h0τ, le_refl τ⟩
        (fun u hu => (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
          ⟨by linarith [hu.1, hτ.2, hε_fl2_le], by linarith [hu.2, hτ.1, hε_fl2_le, hε_fl_pos]⟩).1)
        (fun u hu => (hψ_fl_ode q hq1 u
          ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.2, hε_fl2_le]⟩).1)
        (fun u hu i => by
          have hd := (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
            ⟨by linarith [hu.1, hτ.2, hε_fl2_le],
             by linarith [hu.2, hτ.1, hε_fl2_le, hε_fl_pos]⟩).2
          have hsub : HasDerivAt (fun w => w - τ) 1 u := by
            simpa using (hasDerivAt_id u).sub_const τ
          have hc := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            (u - τ) hd).comp u hsub
          simpa [Function.comp_def] using hc)
        (fun u hu i =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            u (hψ_fl_ode q hq1 u
              ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.2, hε_fl2_le]⟩).2)
        (by rw [sub_self, hψ_fl_zero _ hqτ])
      simpa [zero_sub, hψ_fl_zero q hq1] using heq 0 ⟨le_refl 0, h0τ⟩
    · have heq := ode_unique_on_Icc hW₁_open hZ₃_cd1
        (γ₁ := fun u => ψ_fl (ψ_fl q τ) (u - τ)) (γ₂ := ψ_fl q)
        (a := τ) (b := 0) (t₀ := τ) ⟨le_refl τ, hτ0⟩
        (fun u hu => (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
          ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.1, hε_fl2_le]⟩).1)
        (fun u hu => (hψ_fl_ode q hq1 u
          ⟨by linarith [hu.1, hτ.1, hε_fl2_le], by linarith [hu.2, hε_fl_pos]⟩).1)
        (fun u hu i => by
          have hd := (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
            ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.1, hε_fl2_le]⟩).2
          have hsub : HasDerivAt (fun w => w - τ) 1 u := by
            simpa using (hasDerivAt_id u).sub_const τ
          have hc := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            (u - τ) hd).comp u hsub
          simpa [Function.comp_def] using hc)
        (fun u hu i =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            u (hψ_fl_ode q hq1 u
              ⟨by linarith [hu.1, hτ.1, hε_fl2_le], by linarith [hu.2, hε_fl_pos]⟩).2)
        (by rw [sub_self, hψ_fl_zero _ hqτ])
      simpa [zero_sub, hψ_fl_zero q hq1] using heq 0 ⟨hτ0, le_refl 0⟩
  have hflow_under_iff : ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
      s_coord (ψ_fl q τ) < v (x_coord (ψ_fl q τ)) ↔ s_coord q < v (x_coord q) := by
    intro q hq τ hτ
    constructor
    · intro hlt_τ
      have hqτ : ψ_fl q τ ∈ Metric.ball q₀ r_fl := hψ_maps_ball q hq τ hτ
      have hneg_τ : -τ ∈ Ioo (-ε_fl) ε_fl :=
        ⟨by linarith [hτ.2, hε_fl2_le], by linarith [hτ.1, hε_fl2_le]⟩
      have hback := (hflow_under_inv (ψ_fl q τ) hqτ hlt_τ (-τ) hneg_τ).1
      rwa [hψ_inv_tau q hq τ hτ] at hback
    · intro hlt
      exact (hflow_under_inv q (Metric.ball_subset_ball hr_fl2_le hq) hlt τ
        ⟨by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩).1
  have hflow_graph_inv : ∀ q ∈ Metric.ball q₀ r_fl2,
      s_coord q = v (x_coord q) →
      ∀ τ ∈ Ioo (-ε_fl2) ε_fl2, s_coord (ψ_fl q τ) = v (x_coord (ψ_fl q τ)) := by
    intro q hq hseq τ hτ
    have hq_W1 : q ∈ W₁ := hball_fl_sub (Metric.ball_subset_ball hr_fl2_le hq)
    have hnot_lt : ¬ (s_coord (ψ_fl q τ) < v (x_coord (ψ_fl q τ))) := by
      rw [hflow_under_iff q hq τ hτ, hseq]; exact lt_irrefl _
    let δ_q : ℝ := min (s_coord q - (-δ₁)) (r_fl2 - dist q q₀)
    have hδq_pos : 0 < δ_q :=
      lt_min (by linarith [hq_W1.1.2.1]) (sub_pos.mpr (Metric.mem_ball.mp hq))
    let q_n : ℕ → Vec3 := fun n =>
      q₀ + L.mulVec (splitVec3 (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2)))
    have hqn_tend : Tendsto q_n atTop (𝓝 q) := by
      have h0 : Tendsto (fun n : ℕ => s_coord q - δ_q / ((n : ℝ) + 2)) atTop (𝓝 (s_coord q)) := by
        have hd : Tendsto (fun n : ℕ => δ_q / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := δ_q)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := s_coord q)).sub hd
      have hsp : Tendsto (fun n : ℕ => splitVec3 (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2)))
          atTop (𝓝 (splitVec3 (x_coord q) (s_coord q))) :=
        continuous_splitVec3.tendsto (x_coord q, s_coord q) |>.comp
          (tendsto_const_nhds.prodMk_nhds h0)
      have hch := e_L.continuous.tendsto (splitVec3 (x_coord q) (s_coord q)) |>.comp hsp
      have heq_q : e_L (splitVec3 (x_coord q) (s_coord q)) = q := hxs_inv q
      rwa [heq_q] at hch
    have hqn_ball : ∀ᶠ n : ℕ in atTop, q_n n ∈ Metric.ball q₀ r_fl2 :=
      hqn_tend.eventually (Metric.isOpen_ball.mem_nhds hq)
    have hψ_q_tend : Tendsto (fun n => ψ_fl (q_n n) τ) atTop (𝓝 (ψ_fl q τ)) := by
      have hca : ContinuousAt (fun y => ψ_fl y τ) q := by
        have hc1 : ContinuousAt (fun y : Vec3 => (y, τ)) q :=
          continuous_id.continuousAt.prodMk continuousAt_const
        have hmem : (q, τ) ∈ Metric.ball q₀ r_fl ×ˢ Ioo (-ε_fl) ε_fl :=
          ⟨Metric.ball_subset_ball hr_fl2_le hq,
           by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩
        exact ContinuousAt.comp (g := uncurry ψ_fl) (f := fun y : Vec3 => (y, τ))
          (hψ_fl_cd.continuousOn.continuousAt
            ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hmem)) hc1
      exact hca.tendsto.comp hqn_tend
    have hqτ_W1 : ψ_fl q τ ∈ W₁ :=
      (hψ_fl_ode q (Metric.ball_subset_ball hr_fl2_le hq) τ
        ⟨by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩).1
    have hxqτ_ρ : x_coord (ψ_fl q τ) ∈ euclidBall2 0 ρ_x := by
      have hx1 := hqτ_W1.1.1
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hle_lim : s_coord (ψ_fl q τ) ≤ v (x_coord (ψ_fl q τ)) := by
      have hs_t : Tendsto (fun n => s_coord (ψ_fl (q_n n) τ)) atTop (𝓝 (s_coord (ψ_fl q τ))) :=
        hs_coord_cd.continuous.tendsto _ |>.comp hψ_q_tend
      have hv_t : Tendsto (fun n => v (x_coord (ψ_fl (q_n n) τ))) atTop
          (𝓝 (v (x_coord (ψ_fl q τ)))) :=
        ((hv_cont_B.continuousAt ((isOpen_euclidBall2 0 ρ_x).mem_nhds hxqτ_ρ)).tendsto).comp
          (hx_coord_cd.continuous.tendsto _ |>.comp hψ_q_tend)
      have hev_lt : ∀ᶠ n : ℕ in atTop,
          s_coord (ψ_fl (q_n n) τ) ≤ v (x_coord (ψ_fl (q_n n) τ)) := by
        filter_upwards [hqn_ball] with n hn_b
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfp : 0 < δ_q / ((n : ℝ) + 2) := div_pos hδq_pos hden
        have hc := hxs_chart (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2))
        have hlt_n : s_coord (q_n n) < v (x_coord (q_n n)) := by
          dsimp [q_n]; rw [hc.1, hc.2, ← hseq]; linarith
        exact le_of_lt ((hflow_under_iff (q_n n) hn_b τ hτ).mpr hlt_n)
      exact le_of_tendsto_of_tendsto hs_t hv_t hev_lt
    exact le_antisymm hle_lim (not_lt.mp hnot_lt)

  let w₀ : Vec3 := L⁻¹.mulVec (Z₃_tilde q₀)
  have hw₀_xy_pos : 0 < (w₀ 0) ^ 2 + (w₀ 1) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hw0_0 : w₀ 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₀ 1)]) (sq_nonneg _))
    have hw0_1 : w₀ 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₀ 0)]) (sq_nonneg _))
    have hw0_ne : w₀ ≠ 0 := by
      intro h0
      have hZ0 : Z₃_tilde q₀ = 0 := by
        have := congr_arg L.mulVec h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hbox.det_unit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        exact this
      rw [hZ0] at hZ_q0_timelike
      unfold quadForm3 bilinForm3 at hZ_q0_timelike; simp at hZ_q0_timelike
    have hw0_2_ne : w₀ 2 ≠ 0 := by
      intro h2; apply hw0_ne; ext i; fin_cases i <;> assumption
    have hq0_b2 : q₀ ∈ Metric.ball q₀ r_fl2 := Metric.mem_ball_self hr_fl2_pos
    have hq0_seq : s_coord q₀ = v (x_coord q₀) := by
      have h0 : q₀ = q₀ + L.mulVec (splitVec3 0 0) := by
        rw [splitVec3_zero, Matrix.mulVec_zero, add_zero]
      have hc := hxs_chart 0 0
      rw [← h0] at hc; rw [hc.1, hc.2, hbox.v_zero]
    let u_curve : ℝ → Vec3 := fun τ => L⁻¹.mulVec (ψ_fl q₀ τ - q₀)
    have hu_hd : ∀ i : Fin 3, HasDerivAt (fun τ => u_curve τ i) (w₀ i) 0 := by
      intro i
      have hd0 := (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) 0
        ⟨neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩).2
      rw [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)] at hd0
      have hfn : (fun τ => u_curve τ i) =
          fun τ => ∑ j : Fin 3, L⁻¹ i j * (ψ_fl q₀ τ j - q₀ j) := by
        ext τ; simp [u_curve, Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum : HasDerivAt (fun τ => ∑ j : Fin 3, L⁻¹ i j * (ψ_fl q₀ τ j - q₀ j))
          (∑ j : Fin 3, L⁻¹ i j * Z₃_tilde q₀ j) 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hj : HasDerivAt (fun τ => ψ_fl q₀ τ j) (Z₃_tilde q₀ j) 0 :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).comp_hasDerivAt
            0 hd0
        simpa using (hj.sub_const (q₀ j)).const_mul (L⁻¹ i j)
      simpa [w₀, Matrix.mulVec, dotProduct] using hsum
    have hu0 : u_curve 0 = 0 := by
      dsimp [u_curve]; rw [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos), sub_self, Matrix.mulVec_zero]
    let τ_seq : ℕ → ℝ := fun n => ε_fl2 / ((n : ℝ) + 2)
    have hτ_pos : ∀ n : ℕ, 0 < τ_seq n ∧ τ_seq n < ε_fl2 := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨div_pos hε_fl2_pos hden, ?_⟩
      rw [div_lt_iff₀ hden]; nlinarith [hε_fl2_pos, Nat.cast_nonneg (α := ℝ) n]
    have hτ_tend : Tendsto τ_seq atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ne_of_gt (hτ_pos n).1⟩
      simpa [τ_seq] using (tendsto_const_nhds (x := ε_fl2)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hquot : ∀ i : Fin 3,
        Tendsto (fun n => u_curve (τ_seq n) i / τ_seq n) atTop (𝓝 (w₀ i)) := by
      intro i
      have hsl := (hu_hd i).tendsto_slope_zero
      have hfn : (fun n => u_curve (τ_seq n) i / τ_seq n) =
          (fun t => t⁻¹ • (u_curve (0 + t) i - u_curve 0 i)) ∘ τ_seq := by
        ext n; simp [zero_add, hu0, smul_eq_mul, div_eq_inv_mul]
      rw [hfn]; exact hsl.comp hτ_tend
    have hlip_seq : ∀ n : ℕ,
        |u_curve (τ_seq n) 2 / τ_seq n| ≤
          K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                             (u_curve (τ_seq n) 1 / τ_seq n) ^ 2) := by
      intro n
      have hτ_Ioo : τ_seq n ∈ Ioo (-ε_fl2) ε_fl2 :=
        ⟨lt_trans (neg_lt_zero.mpr hε_fl2_pos) (hτ_pos n).1, (hτ_pos n).2⟩
      have hseq_n := hflow_graph_inv q₀ hq0_b2 hq0_seq (τ_seq n) hτ_Ioo
      have hW1_n : ψ_fl q₀ (τ_seq n) ∈ W₁ :=
        (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) (τ_seq n)
          ⟨by linarith [hτ_Ioo.1, hε_fl2_le], by linarith [hτ_Ioo.2, hε_fl2_le]⟩).1
      have hx_n_ρ : x_coord (ψ_fl q₀ (τ_seq n)) ∈ euclidBall2 0 ρ_x := by
        have hx1 := hW1_n.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
      have h0_ρ : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
        ⟨hbox.ρ_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hbox.ρ_pos⟩
      have hlip := hbox.v_lip 0 h0_ρ (x_coord (ψ_fl q₀ (τ_seq n))) hx_n_ρ
      simp only [hbox.v_zero, sub_zero, ← hseq_n] at hlip
      have hτp : 0 < τ_seq n := (hτ_pos n).1
      have hdiv := div_le_div_of_nonneg_right hlip (le_of_lt hτp)
      have hlhs : |s_coord (ψ_fl q₀ (τ_seq n))| / τ_seq n = |u_curve (τ_seq n) 2 / τ_seq n| := by
        rw [abs_div, abs_of_pos hτp]
      have hrhs : K_lip * euclidNorm2 (x_coord (ψ_fl q₀ (τ_seq n))) / τ_seq n =
          K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                             (u_curve (τ_seq n) 1 / τ_seq n) ^ 2) := by
        have hsq_eq : euclidSqFin 2 (x_coord (ψ_fl q₀ (τ_seq n))) / (τ_seq n) ^ 2 =
            (u_curve (τ_seq n) 0 / τ_seq n) ^ 2 + (u_curve (τ_seq n) 1 / τ_seq n) ^ 2 := by
          unfold euclidSqFin
          simp only [Fin.sum_univ_two, x_coord, projVec2, u_curve,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [ne_of_gt hτp]
        rw [mul_div_assoc]; congr 1
        unfold euclidNorm2
        rw [← hsq_eq, Real.sqrt_div (euclidSqFin_nonneg 2 _), Real.sqrt_sq (le_of_lt hτp)]
      rwa [hlhs, hrhs] at hdiv
    have hlhs_t : Tendsto (fun n => |u_curve (τ_seq n) 2 / τ_seq n|) atTop (𝓝 |w₀ 2|) :=
      continuous_abs.continuousAt.tendsto.comp (hquot 2)
    have hrhs_t : Tendsto (fun n =>
        K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                           (u_curve (τ_seq n) 1 / τ_seq n) ^ 2)) atTop (𝓝 0) := by
      have hsq0 := ((hquot 0).pow 2).add ((hquot 1).pow 2)
      rw [hw0_0, hw0_1] at hsq0; norm_num at hsq0
      have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      rw [Real.sqrt_zero] at hrt
      simpa using (tendsto_const_nhds (x := K_lip)).mul hrt
    have habs_le0 : |w₀ 2| ≤ 0 := le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hlip_seq)
    exact hw0_2_ne (abs_nonpos_iff.mp habs_le0)
  let r_w : ℝ := Real.sqrt ((w₀ 0) ^ 2 + (w₀ 1) ^ 2)
  have hr_w_pos : 0 < r_w := Real.sqrt_pos.mpr hw₀_xy_pos
  have hr_w_ne : r_w ≠ 0 := ne_of_gt hr_w_pos
  have hr_w_sq : r_w ^ 2 = (w₀ 0) ^ 2 + (w₀ 1) ^ 2 := Real.sq_sqrt (le_of_lt hw₀_xy_pos)
  let c_θ : ℝ := w₀ 0 / r_w
  let s_θ : ℝ := w₀ 1 / r_w
  have hcs_sq : c_θ ^ 2 + s_θ ^ 2 = 1 := by
    dsimp [c_θ, s_θ]; field_simp [hr_w_ne]; linarith [hr_w_sq]
  let R₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c_θ, -s_θ], ![s_θ, c_θ]]
  have hR₂tR₂ : R₂.transpose * R₂ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [R₂, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs_sq]
  have hR₂_sq_norm : ∀ u : Vec2, euclidSqFin 2 (R₂.mulVec u) = euclidSqFin 2 u := by
    intro u
    unfold euclidSqFin
    simp only [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    calc (c_θ * u 0 + -s_θ * u 1) ^ 2 + (s_θ * u 0 + c_θ * u 1) ^ 2
        = (c_θ ^ 2 + s_θ ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
      _ = (u 0) ^ 2 + (u 1) ^ 2 := by rw [hcs_sq, one_mul]
  let E_y : Vec3 := L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0)
  let E_s : Vec3 := L.mulVec ![0, 0, 1]
  let α_y : ℝ := bilinForm3 (h q₀) (Z₃_tilde q₀) E_y / (ρ_tilde q₀) ^ 2
  let α_s : ℝ := bilinForm3 (h q₀) (Z₃_tilde q₀) E_s / (ρ_tilde q₀) ^ 2
  have hρ0_pos : 0 < ρ_tilde q₀ := (hρ_tilde_props_W₁ q₀ hq₀_W₁).1
  have hρ0_sq_ne : (ρ_tilde q₀) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hρ0_pos)
  let q_slice : ℝ → ℝ → Vec3 := fun y s => q₀ + y • E_y + s • E_s
  have hq_slice_chart : ∀ y s : ℝ,
      q_slice y s = q₀ + L.mulVec (splitVec3 (R₂.mulVec ![0, y]) s) := by
    intro y s
    dsimp [q_slice, E_y, E_s]
    have hlin : y • L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0) + s • L.mulVec ![0, 0, 1] =
        L.mulVec (splitVec3 (R₂.mulVec ![0, y]) s) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1
      ext i; fin_cases i <;> simp [splitVec3, R₂, Matrix.mulVec, dotProduct] <;> ring
    rw [add_assoc, hlin]
  let Ψ_flow : Vec3 → Vec3 :=
    fun z => ψ_fl (q_slice (z 1) (z 2)) (z 0 + α_y * z 1 + α_s * z 2)
  let U_dom_fl : Set Vec3 :=
    {z : Vec3 | q_slice (z 1) (z 2) ∈ Metric.ball q₀ r_fl2 ∧
      z 0 + α_y * z 1 + α_s * z 2 ∈ Ioo (-ε_fl2) ε_fl2}
  have hq_slice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => q_slice (z 1) (z 2)) := by
    refine contDiff_pi.mpr fun i => ?_
    have hfn : (fun z : Vec3 => q_slice (z 1) (z 2) i) =
        fun z : Vec3 => q₀ i + coordCLM3 1 z * E_y i + coordCLM3 2 z * E_s i := by
      ext z; simp [q_slice, coordCLM3]
    rw [hfn]
    exact (contDiff_const.add ((coordCLM3 1).contDiff.mul contDiff_const)).add
      ((coordCLM3 2).contDiff.mul contDiff_const)
  have hτ_fl_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0 + α_y * z 1 + α_s * z 2) :=
    ((coordCLM3 0).contDiff.add (contDiff_const.mul (coordCLM3 1).contDiff)).add
      (contDiff_const.mul (coordCLM3 2).contDiff)
  have hU_dom_fl_open : IsOpen U_dom_fl :=
    (Metric.isOpen_ball.preimage hq_slice_cd.continuous).inter
      (isOpen_Ioo.preimage hτ_fl_cd.continuous)
  have h0_Udom_fl : (0 : Vec3) ∈ U_dom_fl := by
    refine ⟨?_, ?_⟩
    · dsimp [q_slice]; simp [Metric.mem_ball_self hr_fl2_pos]
    · simp [neg_lt_zero.mpr hε_fl2_pos, hε_fl2_pos]
  have hΨ_flow_cd_dom : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) U_dom_fl := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow U_dom_fl := by
      refine hψ_fl_cd.comp (hq_slice_cd.prodMk hτ_fl_cd).contDiffOn ?_
      intro z ⟨hz1, hz2⟩
      exact ⟨Metric.ball_subset_ball hr_fl2_le hz1,
             by linarith [hz2.1, hε_fl2_le], by linarith [hz2.2, hε_fl2_le]⟩
    exact fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn hcomp
  have hΨ_flow_0 : Ψ_flow 0 = q₀ := by
    dsimp [Ψ_flow, q_slice]
    simp [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)]
  have hΨ_flow_p0 : ∀ z ∈ U_dom_fl, ∀ i : Fin 3,
      pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i := by
    intro z ⟨hz1, hz2⟩ i
    have hhd := (hψ_fl_ode (q_slice (z 1) (z 2)) (Metric.ball_subset_ball hr_fl2_le hz1)
      (z 0 + α_y * z 1 + α_s * z 2)
      ⟨by linarith [hz2.1, hε_fl2_le], by linarith [hz2.2, hε_fl2_le]⟩).2
    have hproj : HasDerivAt (fun τ => ψ_fl (q_slice (z 1) (z 2)) τ i) (Z₃_tilde (Ψ_flow z) i)
        (z 0 + α_y * z 1 + α_s * z 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
        _ hhd
    have hline : HasDerivAt (fun t : ℝ => (z + t • basisVec3 0) 0 +
        α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2)
        1 0 := by
      have hfn : (fun t : ℝ => (z + t • basisVec3 0) 0 +
          α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2) =
          fun t : ℝ => t + (z 0 + α_y * z 1 + α_s * z 2) := by
        ext t; simp [basisVec3]; ring
      rw [hfn]; simpa using (hasDerivAt_id (0 : ℝ)).add_const (z 0 + α_y * z 1 + α_s * z 2)
    have h0_val : (z + (0 : ℝ) • basisVec3 0) 0 +
        α_y * (z + (0 : ℝ) • basisVec3 0) 1 + α_s * (z + (0 : ℝ) • basisVec3 0) 2 =
        z 0 + α_y * z 1 + α_s * z 2 := by simp
    rw [← h0_val] at hproj
    have hc := hproj.comp (0 : ℝ) hline
    have hcurve : (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i) =
        ((fun τ => ψ_fl (q_slice (z 1) (z 2)) τ i) ∘
          fun t : ℝ => (z + t • basisVec3 0) 0 +
            α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2) := by
      ext t; dsimp [Ψ_flow, Function.comp_def]; simp
    have hc' : HasDerivAt (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i)
        (Z₃_tilde (Ψ_flow z) i) 0 := by
      rw [hcurve]; simpa using hc
    have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) z :=
      (((hΨ_flow_cd_dom i).contDiffAt (hU_dom_fl_open.mem_nhds ⟨hz1, hz2⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hdir : HasDerivAt (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i)
        (pderiv3 0 (fun w => Ψ_flow w i) z) 0 := by
      have hl : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => (z + t • basisVec3 0) j) (basisVec3 0 j) 0 := by
        intro j
        have hfn : (fun t : ℝ => (z + t • basisVec3 0) j) = fun t : ℝ => z j + t * basisVec3 0 j := by
          ext t; simp
        rw [hfn]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec3 0 j)).const_add (z j)
      have hz0 : z + (0 : ℝ) • basisVec3 0 = z := by simp
      rw [← hz0] at hΨ_d
      have h1 := hasDerivAt_comp_vec3 hΨ_d hl
      rw [hz0] at h1
      have hdd : dirDeriv3 (fun w => Ψ_flow w i) z (basisVec3 0) =
          pderiv3 0 (fun w => Ψ_flow w i) z := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      rwa [hdd] at h1
    exact hdir.unique hc'
  have hjac_0_col0 : (jacMatrix3 Ψ_flow 0).mulVec ![1, 0, 0] = Z₃_tilde q₀ := by
    ext i
    simp [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hΨ_flow_p0 0 h0_Udom_fl i, hΨ_flow_0]
  have hjac_0_col1 : (jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0] = E_y + α_y • Z₃_tilde q₀ := by
    ext i
    have hψ_d0 : DifferentiableAt ℝ (uncurry ψ_fl) (q₀, 0) :=
      ((hψ_fl_cd.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
        ⟨Metric.mem_ball_self hr_fl_pos, neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hfd_q : HasFDerivAt (fun q : Vec3 => uncurry ψ_fl (q, 0))
        (ContinuousLinearMap.id ℝ Vec3) q₀ := by
      have hev : (fun q : Vec3 => uncurry ψ_fl (q, 0)) =ᶠ[𝓝 q₀] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_fl_pos)] with q hq
        exact hψ_fl_zero q hq
      exact (hasFDerivAt_id q₀).congr_of_eventuallyEq hev
    have hfd_τ : HasDerivAt (fun τ : ℝ => uncurry ψ_fl (q₀, τ)) (Z₃_tilde q₀) 0 := by
      have hd := (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) 0
        ⟨neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩).2
      rwa [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)] at hd
    have hfd_prod : ∀ (v : Vec3) (a : ℝ),
        fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, a) = v + a • Z₃_tilde q₀ := by
      intro v a
      have hdecomp : (v, a) = (v, (0 : ℝ)) + ((0 : Vec3), a) := by ext <;> simp
      rw [hdecomp, map_add]
      have h1 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, 0) = v := by
        have hc := hψ_d0.hasFDerivAt.comp q₀ ((ContinuousLinearMap.inl ℝ Vec3 ℝ).hasFDerivAt)
        exact congr_arg (fun L => L v) (hc.unique hfd_q)
      have h2 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (0, a) = a • Z₃_tilde q₀ := by
        have hinr : HasDerivAt (fun τ : ℝ => (q₀, τ)) ((0 : Vec3), (1 : ℝ)) 0 :=
          (hasDerivAt_const (0 : ℝ) q₀).prodMk (hasDerivAt_id (0 : ℝ))
        have hc := (hψ_d0.hasFDerivAt.comp_hasDerivAt 0 hinr).unique hfd_τ
        have hsm : ((0 : Vec3), a) = a • ((0 : Vec3), (1 : ℝ)) := by ext <;> simp
        rw [hsm, map_smul, hc]
      rw [h1, h2]
    have hcurve_hd : HasDerivAt (fun y : ℝ => Ψ_flow ![0, y, 0])
        (E_y + α_y • Z₃_tilde q₀) 0 := by
      have garg : HasDerivAt (fun y : ℝ => (q_slice y 0, α_y * y)) (E_y, α_y) 0 := by
        have h1 : HasDerivAt (fun y : ℝ => q_slice y 0) E_y 0 := by
          have hfn : (fun y : ℝ => q_slice y 0) = fun y : ℝ => q₀ + y • E_y := by
            ext y; simp [q_slice]
          rw [hfn]
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E_y).const_add q₀
        have h2 : HasDerivAt (fun y : ℝ => α_y * y) α_y 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul α_y
        exact h1.prodMk h2
      have h0_pt : (q_slice 0 0, α_y * (0 : ℝ)) = (q₀, 0) := by simp [q_slice]
      have hd_u : HasFDerivAt (uncurry ψ_fl) (fderiv ℝ (uncurry ψ_fl) (q₀, 0))
          (q_slice 0 0, α_y * (0 : ℝ)) := by rw [h0_pt]; exact hψ_d0.hasFDerivAt
      have hc := hd_u.comp_hasDerivAt 0 garg
      rw [hfd_prod E_y α_y] at hc
      have hfn : (fun y : ℝ => Ψ_flow ![0, y, 0]) =
          fun y : ℝ => uncurry ψ_fl (q_slice y 0, α_y * y) := by
        ext y; simp [Ψ_flow]
      rwa [hfn]
    have hproj_hd : HasDerivAt (fun y : ℝ => Ψ_flow ![0, y, 0] i)
        ((E_y + α_y • Z₃_tilde q₀) i) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
        0 hcurve_hd
    have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) 0 :=
      (((hΨ_flow_cd_dom i).contDiffAt (hU_dom_fl_open.mem_nhds h0_Udom_fl)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hdir : HasDerivAt (fun y : ℝ => Ψ_flow ![0, y, 0] i)
        (pderiv3 1 (fun w => Ψ_flow w i) 0) 0 := by
      have hl : ∀ j : Fin 3, HasDerivAt (fun y : ℝ => (![0, y, 0] : Vec3) j) (basisVec3 1 j) 0 := by
        intro j; fin_cases j
        · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [basisVec3] using hasDerivAt_id' (0 : ℝ)
        · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hz0 : (![0, (0 : ℝ), 0] : Vec3) = 0 := by ext j; fin_cases j <;> rfl
      rw [← hz0] at hΨ_d
      have h1 := hasDerivAt_comp_vec3 hΨ_d hl
      rw [hz0] at h1
      have hdd : dirDeriv3 (fun w => Ψ_flow w i) 0 (basisVec3 1) =
          pderiv3 1 (fun w => Ψ_flow w i) 0 := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      rwa [hdd] at h1
    have hp1_eq : pderiv3 1 (fun w => Ψ_flow w i) 0 = (E_y + α_y • Z₃_tilde q₀) i :=
      hdir.unique hproj_hd
    simpa [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hp1_eq
  have hjac_0_col2 : (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1] = E_s + α_s • Z₃_tilde q₀ := by
    ext i
    have hψ_d0 : DifferentiableAt ℝ (uncurry ψ_fl) (q₀, 0) :=
      ((hψ_fl_cd.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
        ⟨Metric.mem_ball_self hr_fl_pos, neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hfd_q : HasFDerivAt (fun q : Vec3 => uncurry ψ_fl (q, 0))
        (ContinuousLinearMap.id ℝ Vec3) q₀ := by
      have hev : (fun q : Vec3 => uncurry ψ_fl (q, 0)) =ᶠ[𝓝 q₀] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_fl_pos)] with q hq
        exact hψ_fl_zero q hq
      exact (hasFDerivAt_id q₀).congr_of_eventuallyEq hev
    have hfd_τ : HasDerivAt (fun τ : ℝ => uncurry ψ_fl (q₀, τ)) (Z₃_tilde q₀) 0 := by
      have hd := (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) 0
        ⟨neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩).2
      rwa [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)] at hd
    have hfd_prod : ∀ (v : Vec3) (a : ℝ),
        fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, a) = v + a • Z₃_tilde q₀ := by
      intro v a
      have hdecomp : (v, a) = (v, (0 : ℝ)) + ((0 : Vec3), a) := by ext <;> simp
      rw [hdecomp, map_add]
      have h1 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, 0) = v := by
        have hc := hψ_d0.hasFDerivAt.comp q₀ ((ContinuousLinearMap.inl ℝ Vec3 ℝ).hasFDerivAt)
        exact congr_arg (fun L => L v) (hc.unique hfd_q)
      have h2 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (0, a) = a • Z₃_tilde q₀ := by
        have hinr : HasDerivAt (fun τ : ℝ => (q₀, τ)) ((0 : Vec3), (1 : ℝ)) 0 :=
          (hasDerivAt_const (0 : ℝ) q₀).prodMk (hasDerivAt_id (0 : ℝ))
        have hc := (hψ_d0.hasFDerivAt.comp_hasDerivAt 0 hinr).unique hfd_τ
        have hsm : ((0 : Vec3), a) = a • ((0 : Vec3), (1 : ℝ)) := by ext <;> simp
        rw [hsm, map_smul, hc]
      rw [h1, h2]
    have hcurve_hd : HasDerivAt (fun s : ℝ => Ψ_flow ![0, 0, s])
        (E_s + α_s • Z₃_tilde q₀) 0 := by
      have garg : HasDerivAt (fun s : ℝ => (q_slice 0 s, α_s * s)) (E_s, α_s) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => q_slice 0 s) E_s 0 := by
          have hfn : (fun s : ℝ => q_slice 0 s) = fun s : ℝ => q₀ + s • E_s := by
            ext s; simp [q_slice]
          rw [hfn]
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E_s).const_add q₀
        have h2 : HasDerivAt (fun s : ℝ => α_s * s) α_s 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul α_s
        exact h1.prodMk h2
      have h0_pt : (q_slice 0 0, α_s * (0 : ℝ)) = (q₀, 0) := by simp [q_slice]
      have hd_u : HasFDerivAt (uncurry ψ_fl) (fderiv ℝ (uncurry ψ_fl) (q₀, 0))
          (q_slice 0 0, α_s * (0 : ℝ)) := by rw [h0_pt]; exact hψ_d0.hasFDerivAt
      have hc := hd_u.comp_hasDerivAt 0 garg
      rw [hfd_prod E_s α_s] at hc
      have hfn : (fun s : ℝ => Ψ_flow ![0, 0, s]) =
          fun s : ℝ => uncurry ψ_fl (q_slice 0 s, α_s * s) := by
        ext s; simp [Ψ_flow]
      rwa [hfn]
    have hproj_hd : HasDerivAt (fun s : ℝ => Ψ_flow ![0, 0, s] i)
        ((E_s + α_s • Z₃_tilde q₀) i) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
        0 hcurve_hd
    have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) 0 :=
      (((hΨ_flow_cd_dom i).contDiffAt (hU_dom_fl_open.mem_nhds h0_Udom_fl)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hdir : HasDerivAt (fun s : ℝ => Ψ_flow ![0, 0, s] i)
        (pderiv3 2 (fun w => Ψ_flow w i) 0) 0 := by
      have hl : ∀ j : Fin 3, HasDerivAt (fun s : ℝ => (![0, 0, s] : Vec3) j) (basisVec3 2 j) 0 := by
        intro j; fin_cases j
        · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [basisVec3] using hasDerivAt_id' (0 : ℝ)
      have hz0 : (![0, 0, (0 : ℝ)] : Vec3) = 0 := by ext j; fin_cases j <;> rfl
      rw [← hz0] at hΨ_d
      have h1 := hasDerivAt_comp_vec3 hΨ_d hl
      rw [hz0] at h1
      have hdd : dirDeriv3 (fun w => Ψ_flow w i) 0 (basisVec3 2) =
          pderiv3 2 (fun w => Ψ_flow w i) 0 := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      rwa [hdd] at h1
    have hp2_eq : pderiv3 2 (fun w => Ψ_flow w i) 0 = (E_s + α_s • Z₃_tilde q₀) i :=
      hdir.unique hproj_hd
    simpa [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hp2_eq
  have horth_col1 :
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) = 0 := by
    rw [hjac_0_col1]
    have hlin : bilinForm3 (h q₀) (Z₃_tilde q₀) (E_y + α_y • Z₃_tilde q₀) =
        bilinForm3 (h q₀) (Z₃_tilde q₀) E_y + α_y * quadForm3 (h q₀) (Z₃_tilde q₀) := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, (hρ_tilde_props_W₁ q₀ hq₀_W₁).2]
    dsimp [α_y]; field_simp [hρ0_sq_ne]; ring
  have horth_col2 :
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) = 0 := by
    rw [hjac_0_col2]
    have hlin : bilinForm3 (h q₀) (Z₃_tilde q₀) (E_s + α_s • Z₃_tilde q₀) =
        bilinForm3 (h q₀) (Z₃_tilde q₀) E_s + α_s * quadForm3 (h q₀) (Z₃_tilde q₀) := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, (hρ_tilde_props_W₁ q₀ hq₀_W₁).2]
    dsimp [α_s]; field_simp [hρ0_sq_ne]; ring
  have hdet_Ψ0 : IsUnit (jacMatrix3 Ψ_flow 0).det := by
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := L⁻¹ * jacMatrix3 Ψ_flow 0
    have hM₀_col0 : M₀.mulVec ![1, 0, 0] = w₀ := by
      dsimp [M₀, w₀]; rw [← Matrix.mulVec_mulVec, hjac_0_col0]
    have hM₀_col1 : M₀.mulVec ![0, 1, 0] = splitVec3 (R₂.mulVec ![0, 1]) 0 + α_y • w₀ := by
      dsimp [M₀, E_y, w₀]
      rw [← Matrix.mulVec_mulVec, hjac_0_col1, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hbox.det_unit, Matrix.one_mulVec]
    have hM₀_col2 : M₀.mulVec ![0, 0, 1] = ![0, 0, 1] + α_s • w₀ := by
      dsimp [M₀, E_s, w₀]
      rw [← Matrix.mulVec_mulVec, hjac_0_col2, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hbox.det_unit, Matrix.one_mulVec]
    have hM₀_entries : ∀ i : Fin 3,
        M₀ i 0 = w₀ i ∧
        M₀ i 1 = (splitVec3 (R₂.mulVec ![0, 1]) 0) i + α_y * w₀ i ∧
        M₀ i 2 = (![0, 0, 1] : Vec3) i + α_s * w₀ i := by
      intro i
      have h0 := congr_fun hM₀_col0 i
      have h1 := congr_fun hM₀_col1 i
      have h2 := congr_fun hM₀_col2 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_one, mul_zero, add_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    have hM₀_det : M₀.det = r_w := by
      rw [Matrix.det_fin_three]
      simp only [(hM₀_entries 0).1, (hM₀_entries 0).2.1, (hM₀_entries 0).2.2,
        (hM₀_entries 1).1, (hM₀_entries 1).2.1, (hM₀_entries 1).2.2,
        (hM₀_entries 2).1, (hM₀_entries 2).2.1, (hM₀_entries 2).2.2]
      simp only [splitVec3, R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue, mul_zero, mul_one, zero_add]
      dsimp [c_θ, s_θ]
      field_simp [hr_w_ne]
      linarith [hr_w_sq]
    have hprod : (L * M₀).det = L.det * M₀.det := Matrix.det_mul L M₀
    have hLM₀ : L * M₀ = jacMatrix3 Ψ_flow 0 := by
      dsimp [M₀]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hbox.det_unit, Matrix.one_mul]
    rw [hLM₀, hM₀_det] at hprod
    rw [hprod]
    exact hbox.det_unit.mul (isUnit_iff_ne_zero.mpr hr_w_ne)
  obtain ⟨V_z0, V_q0, Ψ_flow_inv, hVz0_open, h0_Vz0, hVz0_sub_dom, hVq0_open, hq0_Vq0,
    hmaps_Vz0, hmaps_Vq0, hleft_0, hright_0, hdet_Vz0, hΨ_inv_cd0⟩ :=
    exists_smooth_local_diffeo3 hU_dom_fl_open hΨ_flow_cd_dom h0_Udom_fl hdet_Ψ0
  let v_S : ℝ → ℝ := fun y => v (R₂.mulVec ![0, y])
  have hv_S_0 : v_S 0 = 0 := by
    dsimp [v_S]
    have h0 : R₂.mulVec ![0, (0 : ℝ)] = 0 := by ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct]
    rw [h0, hbox.v_zero]
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ := Metric.isOpen_iff.mp hVz0_open 0 h0_Vz0
  let r_s : ℝ := min (r_box / 2) (δ₁ / 2)
  have hr_s_pos : 0 < r_s := lt_min (half_pos hr_box_pos) (half_pos hδ₁_pos)
  let δ_ϕ : ℝ := r_box / 2
  have hδ_ϕ_pos : 0 < δ_ϕ := half_pos hr_box_pos
  let r_y : ℝ := min (min (r_box / 2) (ρ₁ / 2)) (r_s / (2 * (K_lip + 1)))
  have hr_y_pos : 0 < r_y :=
    lt_min (lt_min (half_pos hr_box_pos) (half_pos hρ₁_pos))
      (div_pos hr_s_pos (by linarith [hbox.K_pos]))
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have h0_Bz : (0 : Vec3) ∈ B_z :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩,
     ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩,
     ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  have hBz_sub_Vz0 : B_z ⊆ V_z0 := by
    intro z ⟨hz0, hz1, hz2⟩
    apply hr_box_sub
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_box_pos]
    intro i; rw [Real.norm_eq_abs]
    have hy_le : r_y ≤ r_box / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hs_le : r_s ≤ r_box / 2 := min_le_left _ _
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have := abs_lt.mpr hz0; dsimp [δ_ϕ] at this; linarith only [this, hr_box_pos]
    · have := abs_lt.mpr hz1; linarith only [this, hr_box_pos, hy_le]
    · have := abs_lt.mpr hz2; linarith only [this, hr_box_pos, hs_le]
  let U_fl : Set Vec3 := V_q0 ∩ Ψ_flow_inv ⁻¹' B_z
  have hU_fl_open : IsOpen U_fl :=
    (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.isOpen_inter_preimage hVq0_open hBz_open
  have hΨ_inv_q0 : Ψ_flow_inv q₀ = 0 := by
    rw [← hΨ_flow_0]; exact hleft_0 0 h0_Vz0
  have hq0_Vq0' : q₀ ∈ V_q0 := hΨ_flow_0 ▸ hq0_Vq0
  have hq0_Ufl : q₀ ∈ U_fl := ⟨hq0_Vq0', by change Ψ_flow_inv q₀ ∈ B_z; rw [hΨ_inv_q0]; exact h0_Bz⟩
  have hmaps_Bz_Ufl : MapsTo Ψ_flow B_z U_fl := by
    intro z hz
    have hz_Vz0 : z ∈ V_z0 := hBz_sub_Vz0 hz
    refine ⟨hmaps_Vz0 hz_Vz0, ?_⟩
    change Ψ_flow_inv (Ψ_flow z) ∈ B_z
    rw [hleft_0 z hz_Vz0]; exact hz
  have hmaps_Ufl_Bz : MapsTo Ψ_flow_inv U_fl B_z := fun _ hq => hq.2
  have hU_fl_sub_W1 : U_fl ⊆ W₁ := by
    intro q hq
    have hz : Ψ_flow_inv q ∈ B_z := hq.2
    have hz_dom : Ψ_flow_inv q ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hq.1).symm
    rw [hq_eq]
    exact (hψ_fl_ode _ (Metric.ball_subset_ball hr_fl2_le hz_dom.1) _
      ⟨by linarith [hz_dom.2.1, hε_fl2_le], by linarith [hz_dom.2.2, hε_fl2_le]⟩).1
  have hU_fl_erg : U_fl ⊆ S.openErgoregion3 \ closure P.C_minus :=
    fun _ hq => hW_raw_erg (hU_fl_sub_W1 hq).1
  have hR₂_y_in_ρ₁ : ∀ y ∈ Ioo (-r_y) r_y, R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ₁ := by
    intro y hy
    refine ⟨hρ₁_pos, ?_⟩
    rw [sub_zero, hR₂_sq_norm]
    unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    have habs : |y| < r_y := abs_lt.mpr hy
    have hry_le : r_y ≤ ρ₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hlt : |y| < ρ₁ := by linarith [hρ₁_pos]
    have hsq : y ^ 2 < ρ₁ ^ 2 := by
      rw [← sq_abs y]; exact sq_lt_sq' (by linarith [abs_nonneg y, hρ₁_pos]) hlt
    linarith
  have hv_S_lip : ∀ y₁ ∈ Ioo (-r_y) r_y, ∀ y₂ ∈ Ioo (-r_y) r_y,
      |v_S y₂ - v_S y₁| ≤ K_lip * |y₂ - y₁| := by
    intro y₁ hy₁ y₂ hy₂
    have hx₁ : R₂.mulVec ![0, y₁] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y₁ hy₁
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hx₂ : R₂.mulVec ![0, y₂] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y₂ hy₂
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hlip := hbox.v_lip _ hx₁ _ hx₂
    have hdiff : R₂.mulVec ![0, y₂] - R₂.mulVec ![0, y₁] = R₂.mulVec ![0, y₂ - y₁] := by
      rw [← Matrix.mulVec_sub]; congr 1; ext a; fin_cases a <;> simp
    have hnorm : euclidNorm2 (R₂.mulVec ![0, y₂ - y₁]) = |y₂ - y₁| := by
      unfold euclidNorm2
      rw [hR₂_sq_norm]
      unfold euclidSqFin; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    rw [hdiff, hnorm] at hlip
    exact hlip
  have hv_S_abs : ∀ y ∈ Ioo (-r_y) r_y,
      |v_S y| ≤ r_s / 2 ∧ R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x := by
    intro y hy
    have hx_ρ : R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y hy
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    refine ⟨?_, hx_ρ⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩
    have hlip := hv_S_lip 0 h0_mem y hy
    rw [hv_S_0, sub_zero, sub_zero] at hlip
    have habs : |y| < r_y := abs_lt.mpr hy
    have hry_le : r_y ≤ r_s / (2 * (K_lip + 1)) := min_le_right _ _
    have h1 : K_lip * |y| ≤ (K_lip + 1) * (r_s / (2 * (K_lip + 1))) := by
      nlinarith [hbox.K_pos, abs_nonneg y, habs, hry_le, hr_s_pos]
    have h2 : (K_lip + 1) * (r_s / (2 * (K_lip + 1))) = r_s / 2 := by
      have : K_lip + 1 ≠ 0 := by linarith [hbox.K_pos]
      field_simp [this]
    linarith
  have hv_S_semiconv : ConvexOn ℝ (Ioo (-r_y) r_y) (fun y => v_S y + C' * y ^ 2) := by
    refine ⟨convex_Ioo (-r_y) r_y, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
    have hx₁ : R₂.mulVec ![0, y₁] ∈ euclidBall2 0 ρ_x := (hv_S_abs y₁ hy₁).2
    have hx₂ : R₂.mulVec ![0, y₂] ∈ euclidBall2 0 ρ_x := (hv_S_abs y₂ hy₂).2
    have hc := hbox.v_semiconvex.2 hx₁ hx₂ ha hb hab
    have hlin : a • R₂.mulVec ![0, y₁] + b • R₂.mulVec ![0, y₂] =
        R₂.mulVec ![0, a * y₁ + b * y₂] := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1; ext k; fin_cases k <;> simp
    have hsq_u : ∀ u : ℝ, euclidSqFin 2 (R₂.mulVec ![0, u]) = u ^ 2 := by
      intro u; rw [hR₂_sq_norm]; unfold euclidSqFin; simp [Fin.sum_univ_two]
    dsimp [v_S]
    rw [hlin] at hc
    dsimp only at hc
    rw [hsq_u, hsq_u, hsq_u] at hc
    simpa [smul_eq_mul] using hc
  have hv_S_cont : ContinuousOn v_S (Ioo (-r_y) r_y) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    refine ⟨ε / (K_lip + 1), div_pos hε (by linarith [hbox.K_pos]), fun y' hy' hyy' => ?_⟩
    rw [Real.dist_eq] at hyy' ⊢
    have hlip := hv_S_lip y hy y' hy'
    have : K_lip * |y' - y| < (K_lip + 1) * (ε / (K_lip + 1)) := by
      nlinarith [hbox.K_pos, abs_nonneg (y' - y), hyy', hε]
    have h2 : (K_lip + 1) * (ε / (K_lip + 1)) = ε := by
      have : K_lip + 1 ≠ 0 := by linarith [hbox.K_pos]
      field_simp [this]
    linarith
  have hBz_under : ∀ z ∈ B_z, z 2 < v_S (z 1) →
      Ψ_flow z ∈ extDomain3 S P H ∧ Z₃_tilde (Ψ_flow z) = Z₃ (Ψ_flow z) := by
    intro z hz hlt
    have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hqs_lt : s_coord (q_slice (z 1) (z 2)) < v (x_coord (q_slice (z 1) (z 2))) := by
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      rw [hc.1, hc.2]; exact hlt
    have hlt_fl : s_coord (Ψ_flow z) < v (x_coord (Ψ_flow z)) :=
      (hflow_under_iff _ hz_dom.1 _ hz_dom.2).mpr hqs_lt
    have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
    exact hZ₃_tilde_eq_under (Ψ_flow z) hW1_fl.1 hlt_fl
  have hBz_graph : ∀ z ∈ B_z, z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H := by
    intro z hz heq
    have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hqs_eq : s_coord (q_slice (z 1) (z 2)) = v (x_coord (q_slice (z 1) (z 2))) := by
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      rw [hc.1, hc.2]; exact heq
    have heq_fl : s_coord (Ψ_flow z) = v (x_coord (Ψ_flow z)) :=
      hflow_graph_inv _ hz_dom.1 hqs_eq _ hz_dom.2
    have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
    have hx_ρ : x_coord (Ψ_flow z) ∈ euclidBall2 0 ρ_x := by
      have hx1 := hW1_fl.1.1
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hfr := hbox.graph_in_frontier _ hx_ρ
    rwa [← heq_fl, hxs_inv] at hfr
  have hBz_pointed :
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) →
      (∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2)) ∧
      (∀ z ∈ B_z, (Ψ_flow z ∈ frontier H ↔ z 2 = v_S (z 1))) := by
    intro hH_iff
    have h1 : ∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2) := by
      intro z hz
      have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
      have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
      have hx_fl_ρ : x_coord (Ψ_flow z) ∈ euclidBall2 0 ρ_x := by
        have hx1 := hW1_fl.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
      have hs_fl_δ : s_coord (Ψ_flow z) ∈ Ioo (-δ_s) δ_s :=
        ⟨lt_trans (neg_lt_neg hδ₁_lt) hW1_fl.1.2.1, lt_trans hW1_fl.1.2.2 hδ₁_lt⟩
      have hiff_fl : Ψ_flow z ∈ H ↔ v (x_coord (Ψ_flow z)) ≤ s_coord (Ψ_flow z) := by
        conv_lhs => rw [← hxs_inv (Ψ_flow z)]
        exact hH_iff _ hx_fl_ρ _ hs_fl_δ
      rw [hiff_fl, ← not_lt, hflow_under_iff _ hz_dom.1 _ hz_dom.2, not_lt]
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      rw [hc.1, hc.2]
    refine ⟨h1, fun z hz => ⟨fun hfr => ?_, hBz_graph z hz⟩⟩
    have hz_ge : v_S (z 1) ≤ z 2 := (h1 z hz).mp (by rw [← hH_closed.closure_eq]; exact hfr.1)
    by_contra hne
    have hz_gt : v_S (z 1) < z 2 := lt_of_le_of_ne hz_ge (Ne.symm hne)
    let U_gt_q : Set Vec3 := {q ∈ U_fl | v_S ((Ψ_flow_inv q) 1) < (Ψ_flow_inv q) 2}
    have hUgt_open : IsOpen U_gt_q := by
      rw [Metric.isOpen_iff]
      intro q ⟨hqU, hq_gt⟩
      obtain ⟨ε₁, hε₁_pos, hB1⟩ := Metric.isOpen_iff.mp hU_fl_open q hqU
      let gap : ℝ := ((Ψ_flow_inv q) 2 - v_S ((Ψ_flow_inv q) 1)) / 2
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      have hinv_ca : ContinuousAt Ψ_flow_inv q :=
        (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.continuousAt (hVq0_open.mem_nhds hqU.1)
      have hinv1_ca : ContinuousAt (fun y : Vec3 => (Ψ_flow_inv y) 1) q :=
        ContinuousAt.comp (g := fun p : Vec3 => p 1) (f := Ψ_flow_inv)
          (continuous_apply 1).continuousAt hinv_ca
      have hv_ca : ContinuousAt (fun y : Vec3 => v_S ((Ψ_flow_inv y) 1)) q :=
        ContinuousAt.comp (g := v_S) (f := fun y : Vec3 => (Ψ_flow_inv y) 1)
          (hv_S_cont.continuousAt (isOpen_Ioo.mem_nhds hqU.2.2.1)) hinv1_ca
      have hs_ca : ContinuousAt (fun y : Vec3 => (Ψ_flow_inv y) 2) q :=
        ContinuousAt.comp (g := fun p : Vec3 => p 2) (f := Ψ_flow_inv)
          (continuous_apply 2).continuousAt hinv_ca
      obtain ⟨ε₂, hε₂_pos, hclose⟩ :=
        Metric.continuousAt_iff.mp (hs_ca.sub hv_ca) gap hgap_pos
      refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun y hy => ?_⟩
      refine ⟨hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)), ?_⟩
      have hd := hclose (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have h1' := (abs_lt.mp hd).1
      dsimp [gap] at h1'; linarith
    have hUgt_sub_H : U_gt_q ⊆ H := by
      intro q ⟨hqU, hq_gt⟩
      have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
      rw [hq_eq, h1 (Ψ_flow_inv q) hqU.2]
      exact le_of_lt hq_gt
    have hΨz_Ugt : Ψ_flow z ∈ U_gt_q := by
      refine ⟨hmaps_Bz_Ufl hz, ?_⟩
      rw [hleft_0 z (hBz_sub_Vz0 hz)]; exact hz_gt
    exact hfr.2 (mem_interior.mpr ⟨U_gt_q, hUgt_sub_H, hUgt_open, hΨz_Ugt⟩)
  have hΨ_cd_Bz : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z :=
    fun i => (hΨ_flow_cd_dom i).mono fun z hz => hVz0_sub_dom (hBz_sub_Vz0 hz)
  have hZ₃_cd_Ufl : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) U_fl :=
    fun i => (hZ₃_tilde_cd_raw i).mono fun _ hq => (hU_fl_sub_W1 hq).1
  have hρ_tilde_cd_Ufl : ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde U_fl :=
    hρ_tilde_cd_W₁.mono hU_fl_sub_W1
  have hUlt_open : IsOpen {z ∈ B_z | z 2 < v_S (z 1)} := by
    have hdiff_cont : ContinuousOn (fun z : Vec3 => z 2 - v_S (z 1)) B_z :=
      (continuous_apply 2).continuousOn.sub
        (hv_S_cont.comp (continuous_apply 1).continuousOn fun z hz => hz.2.1)
    have hpre := hdiff_cont.isOpen_inter_preimage hBz_open
      (isOpen_lt continuous_id (continuous_const (y := (0 : ℝ))))
    convert hpre using 1
    ext z; dsimp; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, sub_lt_zero.mpr h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, sub_lt_zero.mp h2⟩⟩
  have hρ_tilde_eq_under : ∀ q ∈ U_fl ∩ extDomain3 S P H,
      Z₃_tilde q = Z₃ q → ρ_tilde q = ρ q := by
    intro q ⟨hqU, hqW⟩ hZeq
    have hq_erg : q ∈ S.openErgoregion3 := (hU_fl_erg hqU).1
    dsimp [ρ_tilde]
    rw [hZeq, (hρ_props_Wp q ⟨hqW, hq_erg⟩).2.1, neg_neg,
      Real.sqrt_sq (le_of_lt (hρ_props_Wp q ⟨hqW, hq_erg⟩).1)]
  have hcov334_on_le : ∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
      dirDeriv3 ρ_tilde (Ψ_flow z) (Z₃_tilde (Ψ_flow z)) = 0 ∧
      ∀ u : Vec3,
        covDerivAlongVec3 h u Z₃_tilde (Ψ_flow z) =
          (dirDeriv3 ρ_tilde (Ψ_flow z) u / ρ_tilde (Ψ_flow z)) • Z₃_tilde (Ψ_flow z) -
          (bilinForm3 (h (Ψ_flow z)) u (Z₃_tilde (Ψ_flow z)) / ρ_tilde (Ψ_flow z)) •
            gradVec3 h ρ_tilde (Ψ_flow z) := by
    let U_under_q : Set Vec3 := {q ∈ U_fl | (Ψ_flow_inv q) 2 < v_S ((Ψ_flow_inv q) 1)}
    have hU_under_q_open : IsOpen U_under_q := by
      have hinv_cont : ContinuousOn Ψ_flow_inv U_fl :=
        (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.mono inter_subset_left
      have hpre := hinv_cont.isOpen_inter_preimage hU_fl_open hUlt_open
      convert hpre using 1
      ext q; dsimp [U_under_q]
      exact ⟨fun ⟨hq1, hq2⟩ => ⟨hq1, hq1.2, hq2⟩, fun ⟨hq1, _, hq2⟩ => ⟨hq1, hq2⟩⟩
    have hZρ_ev_under : ∀ z ∈ B_z, z 2 < v_S (z 1) →
        Z₃_tilde =ᶠ[𝓝 (Ψ_flow z)] Z₃ ∧ ρ_tilde =ᶠ[𝓝 (Ψ_flow z)] ρ := by
      intro z hz hlt
      have hq_mem : Ψ_flow z ∈ U_under_q := by
        refine ⟨hmaps_Bz_Ufl hz, ?_⟩
        rw [hleft_0 z (hBz_sub_Vz0 hz)]; exact hlt
      refine ⟨?_, ?_⟩
      · filter_upwards [hU_under_q_open.mem_nhds hq_mem] with q ⟨hqU, hq_lt⟩
        have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
        rw [hq_eq]
        exact (hBz_under (Ψ_flow_inv q) hqU.2 hq_lt).2
      · filter_upwards [hU_under_q_open.mem_nhds hq_mem] with q ⟨hqU, hq_lt⟩
        have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
        have hbu := hBz_under (Ψ_flow_inv q) hqU.2 hq_lt
        rw [← hq_eq] at hbu
        exact hρ_tilde_eq_under q ⟨hqU, hbu.1⟩ hbu.2
    have hΨ_pi_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow B_z := contDiffOn_pi.mpr hΨ_cd_Bz
    have hdir_ρ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => dirDeriv3 ρ_tilde (Ψ_flow w) (Z₃_tilde (Ψ_flow w))) B_z := by
      unfold dirDeriv3
      refine ContDiffOn.sum fun i _ => ?_
      exact ((hZ₃_cd_Ufl i).comp hΨ_pi_cd hmaps_Bz_Ufl).mul
        ((contDiffOn_pderiv3_top i hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
    intro z hz hz_le
    refine ⟨?_, fun u => ?_⟩
    · exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hdir_ρ_cd contDiffOn_const
        (fun w hw0 hw1 hw2 hw_lt => by
          have hw : w ∈ B_z := ⟨hw0, hw1, hw2⟩
          obtain ⟨hZev, hρev⟩ := hZρ_ev_under w hw hw_lt
          have hbu := hBz_under w hw hw_lt
          have hq_Wp : Ψ_flow w ∈ extDomain3 S P H ∩ S.openErgoregion3 :=
            ⟨hbu.1, (hU_fl_erg (hmaps_Bz_Ufl hw)).1⟩
          unfold dirDeriv3
          have hp_eq : ∀ i : Fin 3, pderiv3 i ρ_tilde (Ψ_flow w) = pderiv3 i ρ (Ψ_flow w) := by
            intro i; unfold pderiv3; rw [hρev.fderiv_eq]
          simp_rw [hZev.self_of_nhds, hp_eq]
          exact (hρ_props_Wp (Ψ_flow w) hq_Wp).2.2)
        hz.1 hz.2.1 hz.2.2 hz_le).1
    · ext m
      have hlhs_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w => covDerivAlongVec3 h u Z₃_tilde (Ψ_flow w) m) B_z := by
        unfold covDerivAlongVec3
        refine (ContDiffOn.sum fun j _ => (contDiffOn_const (c := u j)).mul
          ((contDiffOn_pderiv3_top j hU_fl_open (hZ₃_cd_Ufl m)).comp hΨ_pi_cd hmaps_Bz_Ufl)).add
          (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
        have hchr : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 h q m i j) U_fl :=
          (contDiffOn_christoffel3_quotientMetric3 S m i j).mono fun q hq => (hU_fl_erg hq).1
        exact ((hchr.comp hΨ_pi_cd hmaps_Bz_Ufl).mul (contDiffOn_const (c := u i))).mul
          ((hZ₃_cd_Ufl j).comp hΨ_pi_cd hmaps_Bz_Ufl)
      have hrhs_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w =>
            ((dirDeriv3 ρ_tilde (Ψ_flow w) u / ρ_tilde (Ψ_flow w)) • Z₃_tilde (Ψ_flow w) -
             (bilinForm3 (h (Ψ_flow w)) u (Z₃_tilde (Ψ_flow w)) / ρ_tilde (Ψ_flow w)) •
              gradVec3 h ρ_tilde (Ψ_flow w)) m) B_z := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hρ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ρ_tilde (Ψ_flow w)) B_z :=
          hρ_tilde_cd_Ufl.comp hΨ_pi_cd hmaps_Bz_Ufl
        have hρ_ne_Bz : ∀ w ∈ B_z, ρ_tilde (Ψ_flow w) ≠ 0 :=
          fun w hw => ne_of_gt (hρ_tilde_props_W₁ (Ψ_flow w) (hU_fl_sub_W1 (hmaps_Bz_Ufl hw))).1
        have hdρ_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => dirDeriv3 ρ_tilde (Ψ_flow w) u) B_z := by
          unfold dirDeriv3
          exact ContDiffOn.sum fun i _ => (contDiffOn_const (c := u i)).mul
            ((contDiffOn_pderiv3_top i hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
        have hbil_u : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun w => bilinForm3 (h (Ψ_flow w)) u (Z₃_tilde (Ψ_flow w))) B_z := by
          unfold bilinForm3
          exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
            ((contDiffOn_const (c := u i)).mul ((hh_cd_Ω i j).comp hΨ_pi_cd
              fun w hw => S.Q_sub_Ω₃ (hU_fl_erg (hmaps_Bz_Ufl hw)).1.1)).mul
              ((hZ₃_cd_Ufl j).comp hΨ_pi_cd hmaps_Bz_Ufl)
        have hgrad_m : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => gradVec3 h ρ_tilde (Ψ_flow w) m) B_z := by
          unfold gradVec3
          refine ContDiffOn.sum fun j _ => ?_
          have hinv_mj : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (h q)⁻¹ m j) U_fl := by
            intro q hq
            have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ (hU_fl_erg hq).1.1
            have hdet_ne : (h q).det ≠ 0 := isUnit_iff_ne_zero.mp (hh_det_erg q (hU_fl_erg hq).1)
            exact (contDiffAt_matrix_inv_entry3
              (fun a b => (hh_cd_Ω a b).contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ))
              hdet_ne m j).contDiffWithinAt
          exact (hinv_mj.comp hΨ_pi_cd hmaps_Bz_Ufl).mul
            ((contDiffOn_pderiv3_top j hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
        exact ((hdρ_u.div hρ_comp hρ_ne_Bz).mul ((hZ₃_cd_Ufl m).comp hΨ_pi_cd hmaps_Bz_Ufl)).sub
          ((hbil_u.div hρ_comp hρ_ne_Bz).mul hgrad_m)
      exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hlhs_cd hrhs_cd
        (fun w hw0 hw1 hw2 hw_lt => by
          have hw : w ∈ B_z := ⟨hw0, hw1, hw2⟩
          obtain ⟨hZev, hρev⟩ := hZρ_ev_under w hw hw_lt
          have hbu := hBz_under w hw hw_lt
          have hq_Wp : Ψ_flow w ∈ extDomain3 S P H ∩ S.openErgoregion3 :=
            ⟨hbu.1, (hU_fl_erg (hmaps_Bz_Ufl hw)).1⟩
          have hpZ_eq : ∀ j k : Fin 3,
              pderiv3 j (fun q => Z₃_tilde q k) (Ψ_flow w) =
                pderiv3 j (fun q => Z₃ q k) (Ψ_flow w) := by
            intro j k; unfold pderiv3
            have hevk : (fun q => Z₃_tilde q k) =ᶠ[𝓝 (Ψ_flow w)] (fun q => Z₃ q k) := by
              filter_upwards [hZev] with y hy; rw [hy]
            rw [hevk.fderiv_eq]
          have hpρ_eq : ∀ j : Fin 3, pderiv3 j ρ_tilde (Ψ_flow w) = pderiv3 j ρ (Ψ_flow w) := by
            intro j; unfold pderiv3; rw [hρev.fderiv_eq]
          have hcov_eq : covDerivAlongVec3 h u Z₃_tilde (Ψ_flow w) m =
              covDerivAlongVec3 h u Z₃ (Ψ_flow w) m := by
            unfold covDerivAlongVec3
            simp_rw [hpZ_eq, hZev.self_of_nhds]
          have hdir_eq : dirDeriv3 ρ_tilde (Ψ_flow w) u = dirDeriv3 ρ (Ψ_flow w) u := by
            unfold dirDeriv3; simp_rw [hpρ_eq]
          have hgrad_eq : gradVec3 h ρ_tilde (Ψ_flow w) m = gradVec3 h ρ (Ψ_flow w) m := by
            unfold gradVec3; simp_rw [hpρ_eq]
          rw [hcov_eq, hcovZ_Wp (Ψ_flow w) hq_Wp u]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hdir_eq, hgrad_eq, hZev.self_of_nhds, hρev.self_of_nhds]
          rfl)
        hz.1 hz.2.1 hz.2.2 hz_le).1
  let h_fl : Sym2Field3 := pullbackMetric3 h Ψ_flow
  have hh_fl_cd : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h_fl z a b) B_z := by
    intro a b
    have hfn : (fun z => h_fl z a b) =
        fun z => ∑ i : Fin 3, ∑ j : Fin 3,
          jacMatrix3 Ψ_flow z i a * h (Ψ_flow z) i j * jacMatrix3 Ψ_flow z j b := by
      ext z; unfold h_fl pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    have hΨ_pi_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow B_z := contDiffOn_pi.mpr hΨ_cd_Bz
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz i a).mul
        ((hh_cd_Ω i j).comp hΨ_pi_cd
          fun z hz => S.Q_sub_Ω₃ (hU_fl_erg (hmaps_Bz_Ufl hz)).1.1)).mul
        (contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz j b)
  have hh_fl_symm : ∀ z ∈ B_z, (h_fl z).IsSymm := by
    intro z hz
    ext a b
    have hsym := hh_symm_erg (Ψ_flow z) (hU_fl_erg (hmaps_Bz_Ufl hz)).1
    have hij : ∀ i j : Fin 3, h (Ψ_flow z) j i = h (Ψ_flow z) i j := fun i j => by
      have := congr_fun (congr_fun hsym i) j
      simpa [Matrix.transpose_apply] using this
    unfold h_fl pullbackMetric3
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hij 1 0, hij 2 0, hij 2 1]; ring
  let emb0 : Vec2 → Vec3 := fun p => ![0, p 0, p 1]
  have hemb0_cd : ContDiff ℝ (⊤ : ℕ∞) emb0 := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact (coordCLM2 0).contDiff
    · exact (coordCLM2 1).contDiff
  have hmaps_U₂_Bz : MapsTo emb0 U₂ B_z :=
    fun p ⟨hp0, hp1⟩ => ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩, hp0, hp1⟩
  let ρ_sq : Vec2 → ℝ := fun p => -h_fl (emb0 p) 0 0
  have hρ_sq_eq_tilde : ∀ p ∈ U₂, ρ_sq p = (ρ_tilde (Ψ_flow (emb0 p))) ^ 2 := by
    intro p hp
    have hz_Bz : emb0 p ∈ B_z := hmaps_U₂_Bz hp
    have hz_dom : emb0 p ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz_Bz)
    have h00 : h_fl (emb0 p) 0 0 = quadForm3 (h (Ψ_flow (emb0 p))) (Z₃_tilde (Ψ_flow (emb0 p))) := by
      unfold h_fl pullbackMetric3 quadForm3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow (emb0 p) i 0 = Z₃_tilde (Ψ_flow (emb0 p)) i :=
        fun i => hΨ_flow_p0 (emb0 p) hz_dom i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
    dsimp [ρ_sq]
    rw [h00, (hρ_tilde_props_W₁ _ (hU_fl_sub_W1 (hmaps_Bz_Ufl hz_Bz))).2, neg_neg]
  have hρ_sq_pos : ∀ p ∈ U₂, 0 < ρ_sq p := by
    intro p hp
    rw [hρ_sq_eq_tilde p hp]
    exact sq_pos_of_pos (hρ_tilde_props_W₁ _ (hU_fl_sub_W1 (hmaps_Bz_Ufl (hmaps_U₂_Bz hp)))).1
  have hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ :=
    ((hh_fl_cd 0 0).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).neg
  let β_fl : Fin 2 → Vec2 → ℝ :=
    fun a p => -h_fl (emb0 p) 0 a.succ / ρ_sq p
  have hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂ :=
    fun a => (((hh_fl_cd 0 a.succ).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).neg).div
      hρ_sq_cd fun p hp => ne_of_gt (hρ_sq_pos p hp)
  have hβ_fl_00 : β_fl 0 0 = 0 := by
    have he0 : emb0 0 = 0 := by ext i; fin_cases i <;> rfl
    have h01 : h_fl 0 0 1 =
        bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) := by
      unfold h_fl pullbackMetric3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow 0 i 0 = Z₃_tilde q₀ i := by
        intro i; rw [← hΨ_flow_0]; exact hΨ_flow_p0 0 h0_Udom_fl i
      simp only [hΨ_flow_0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        hp0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    dsimp [β_fl]; rw [he0, h01, horth_col1, neg_zero, zero_div]
  have hβ_fl_10 : β_fl 1 0 = 0 := by
    have he0 : emb0 0 = 0 := by ext i; fin_cases i <;> rfl
    have h02 : h_fl 0 0 2 =
        bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) := by
      unfold h_fl pullbackMetric3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow 0 i 0 = Z₃_tilde q₀ i := by
        intro i; rw [← hΨ_flow_0]; exact hΨ_flow_p0 0 h0_Udom_fl i
      simp only [hΨ_flow_0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        hp0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    dsimp [β_fl]; rw [he0, h02, horth_col2, neg_zero, zero_div]
  let q_opt : Sym2Field2 :=
    fun p => Matrix.of fun a b =>
      h_fl (emb0 p) a.succ b.succ / ρ_sq p + β_fl a p * β_fl b p
  have hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂ := by
    intro a b
    dsimp [q_opt]
    exact (((hh_fl_cd a.succ b.succ).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).div
      hρ_sq_cd fun p hp => ne_of_gt (hρ_sq_pos p hp)).add ((hβ_fl_cd a).mul (hβ_fl_cd b))
  have hq_opt_symm : ∀ p ∈ U₂, (q_opt p).IsSymm := by
    intro p hp
    ext a b
    have hsym := hh_fl_symm (emb0 p) (hmaps_U₂_Bz hp)
    have h1 : h_fl (emb0 p) b.succ a.succ = h_fl (emb0 p) a.succ b.succ := by
      have := congr_fun (congr_fun hsym a.succ) b.succ
      simpa [Matrix.transpose_apply] using this
    simp only [q_opt, Matrix.transpose_apply, Matrix.of_apply, h1]
    ring
  have hq_opt_posDef : ∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u := by
    intro p hp u hu_ne
    have hz_Bz : emb0 p ∈ B_z := hmaps_U₂_Bz hp
    have hz_dom : emb0 p ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz_Bz)
    let q_pt : Vec3 := Ψ_flow (emb0 p)
    have hq_W1 : q_pt ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz_Bz)
    have hq_erg : q_pt ∈ S.openErgoregion3 := (hU_fl_erg (hmaps_Bz_Ufl hz_Bz)).1
    have hlor3 : IsLorentzianMatrix3 (h q_pt) := isLorentzianMatrix3_quotientMetric3 S hq_erg
    have hρ_p_pos : 0 < ρ_sq p := hρ_sq_pos p hp
    have hρ_p_ne : ρ_sq p ≠ 0 := ne_of_gt hρ_p_pos
    let w_z : Vec3 := ![-(β_fl 0 p * u 0 + β_fl 1 p * u 1), u 0, u 1]
    have hw_z_ne : w_z ≠ 0 := by
      intro h0
      apply hu_ne
      ext a; fin_cases a
      · exact congr_fun h0 1
      · exact congr_fun h0 2
    let X_perp : Vec3 := (jacMatrix3 Ψ_flow (emb0 p)).mulVec w_z
    have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (emb0 p)).det := hdet_Vz0 _ (hBz_sub_Vz0 hz_Bz)
    have hX_perp_ne : X_perp ≠ 0 := by
      intro h0
      apply hw_z_ne
      have := congr_arg (jacMatrix3 Ψ_flow (emb0 p))⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have hp0_col : (jacMatrix3 Ψ_flow (emb0 p)).mulVec ![1, 0, 0] = Z₃_tilde q_pt := by
      ext i
      simpa [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hΨ_flow_p0 (emb0 p) hz_dom i
    have hbil_pull : ∀ v₁ v₂ : Vec3,
        bilinForm3 (h q_pt) ((jacMatrix3 Ψ_flow (emb0 p)).mulVec v₁)
          ((jacMatrix3 Ψ_flow (emb0 p)).mulVec v₂) =
        bilinForm3 (h_fl (emb0 p)) v₁ v₂ := by
      intro v₁ v₂
      unfold h_fl pullbackMetric3 bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    have horth_Z : bilinForm3 (h q_pt) (Z₃_tilde q_pt) X_perp = 0 := by
      rw [← hp0_col, hbil_pull]
      unfold bilinForm3
      simp only [w_z, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        zero_mul, one_mul, add_zero]
      dsimp [β_fl, ρ_sq]
      have h00_ne : h_fl (emb0 p) 0 0 ≠ 0 := by
        have := hρ_p_ne; dsimp [ρ_sq] at this; exact neg_ne_zero.mp this
      field_simp [h00_ne]; ring
    have hquad_rel : quadForm3 (h q_pt) X_perp = ρ_sq p * quadForm2 (q_opt p) u := by
      have h1 : quadForm3 (h q_pt) X_perp = quadForm3 (h_fl (emb0 p)) w_z :=
        hbil_pull w_z w_z
      rw [h1]
      have hsym := hh_fl_symm (emb0 p) hz_Bz
      have hs01 : h_fl (emb0 p) 1 0 = h_fl (emb0 p) 0 1 := by
        have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
      have hs02 : h_fl (emb0 p) 2 0 = h_fl (emb0 p) 0 2 := by
        have := congr_fun (congr_fun hsym 0) 2; simpa [Matrix.transpose_apply] using this
      have hs12 : h_fl (emb0 p) 2 1 = h_fl (emb0 p) 1 2 := by
        have := congr_fun (congr_fun hsym 1) 2; simpa [Matrix.transpose_apply] using this
      unfold quadForm3 bilinForm3 quadForm2 bilinForm2
      simp only [w_z, q_opt, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue, hs01, hs02]
      have h00_eq : h_fl (emb0 p) 0 0 = -ρ_sq p := by dsimp [ρ_sq]; ring
      have h01_eq : h_fl (emb0 p) 0 1 = -ρ_sq p * β_fl 0 p := by
        dsimp [β_fl]; field_simp [hρ_p_ne]
      have h02_eq : h_fl (emb0 p) 0 2 = -ρ_sq p * β_fl 1 p := by
        dsimp [β_fl]; field_simp [hρ_p_ne]
      have h1_succ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
      have h2_succ : (1 : Fin 2).succ = (2 : Fin 3) := rfl
      simp only [h1_succ, h2_succ, h00_eq, h01_eq, h02_eq, hs12]
      field_simp [hρ_p_ne]; ring
    let u_time : Vec3 := (ρ_tilde q_pt)⁻¹ • Z₃_tilde q_pt
    have hρ_qpt_pos : 0 < ρ_tilde q_pt := (hρ_tilde_props_W₁ q_pt hq_W1).1
    have hu_time_norm : quadForm3 (h q_pt) u_time = -1 := by
      have hsc : quadForm3 (h q_pt) u_time =
          ((ρ_tilde q_pt)⁻¹) ^ 2 * quadForm3 (h q_pt) (Z₃_tilde q_pt) := by
        dsimp [u_time]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, (hρ_tilde_props_W₁ q_pt hq_W1).2]
      field_simp [ne_of_gt hρ_qpt_pos]
    have hu_time_orth : bilinForm3 (h q_pt) u_time X_perp = 0 := by
      have hsc : bilinForm3 (h q_pt) u_time X_perp =
          (ρ_tilde q_pt)⁻¹ * bilinForm3 (h q_pt) (Z₃_tilde q_pt) X_perp := by
        dsimp [u_time]; unfold bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, horth_Z, mul_zero]
    have hX_pos : 0 < quadForm3 (h q_pt) X_perp :=
      lorentzian3_pos_on_orth_unit_timelike hlor3 hu_time_norm hu_time_orth hX_perp_ne
    rw [hquad_rel] at hX_pos
    exact pos_of_mul_pos_right hX_pos (le_of_lt hρ_p_pos)
  have hq_opt_det : ∀ p ∈ U₂, IsUnit (q_opt p).det := by
    intro p hp
    have h00_pos : 0 < q_opt p 0 0 := by
      have h1 := hq_opt_posDef p hp ![1, 0] (by intro h0; have := congr_fun h0 0; norm_num at this)
      unfold quadForm2 bilinForm2 at h1
      simpa [Fin.sum_univ_two] using h1
    have hsym := hq_opt_symm p hp
    have h10 : q_opt p 1 0 = q_opt p 0 1 := by
      have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
    let v_orth : Vec2 := ![-q_opt p 0 1, q_opt p 0 0]
    have hv_ne : v_orth ≠ 0 := by
      intro h0; have := congr_fun h0 1; dsimp [v_orth] at this; linarith
    have hv_pos := hq_opt_posDef p hp v_orth hv_ne
    unfold quadForm2 bilinForm2 at hv_pos
    simp only [v_orth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, h10] at hv_pos
    have hdet_eq : (q_opt p).det = q_opt p 0 0 * q_opt p 1 1 - (q_opt p 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, h10]; ring
    have hprod_pos : 0 < q_opt p 0 0 * (q_opt p).det := by
      rw [hdet_eq]; linarith
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (pos_of_mul_pos_right hprod_pos (le_of_lt h00_pos)))
  have hopt_at_zero_phi : ∀ p ∈ U₂,
      h_fl (emb0 p) = opticalWarpedMetric3 ρ_sq β_fl q_opt (emb0 p) := by
    intro p hp
    have hproj : projYS3 (emb0 p) = p := by ext a; fin_cases a <;> rfl
    have hρ_ne : ρ_sq p ≠ 0 := ne_of_gt (hρ_sq_pos p hp)
    have hsym := hh_fl_symm (emb0 p) (hmaps_U₂_Bz hp)
    have hs10 : h_fl (emb0 p) 1 0 = h_fl (emb0 p) 0 1 := by
      have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
    have hs20 : h_fl (emb0 p) 2 0 = h_fl (emb0 p) 0 2 := by
      have := congr_fun (congr_fun hsym 0) 2; simpa [Matrix.transpose_apply] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [opticalWarpedMetric3, hproj, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs10, hs20]
    · dsimp [ρ_sq]; ring
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
  let h_opt3 : Sym2Field3 := opticalWarpedMetric3 ρ_sq β_fl q_opt
  have hh_opt3_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h_opt3 z i j) B_z := by
    have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) projYS3 := by
      refine contDiff_pi.mpr fun a => ?_
      fin_cases a
      · exact (coordCLM3 1).contDiff
      · exact (coordCLM3 2).contDiff
    have hmaps_proj : MapsTo projYS3 B_z U₂ := fun z hz => ⟨hz.2.1, hz.2.2⟩
    have hr_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ρ_sq (projYS3 z)) B_z :=
      hρ_sq_cd.comp hproj_cd.contDiffOn hmaps_proj
    have hb_c : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β_fl a (projYS3 z)) B_z :=
      fun a => (hβ_fl_cd a).comp hproj_cd.contDiffOn hmaps_proj
    have hq_c : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => q_opt (projYS3 z) a b) B_z :=
      fun a b => (hq_opt_cd a b).comp hproj_cd.contDiffOn hmaps_proj
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [h_opt3, opticalWarpedMetric3]
    · exact hr_c.neg
    · exact hr_c.neg.mul (hb_c 0)
    · exact hr_c.neg.mul (hb_c 1)
    · exact hr_c.neg.mul (hb_c 0)
    · exact hr_c.mul ((hq_c 0 0).sub ((hb_c 0).mul (hb_c 0)))
    · exact hr_c.mul ((hq_c 0 1).sub ((hb_c 0).mul (hb_c 1)))
    · exact hr_c.neg.mul (hb_c 1)
    · exact hr_c.mul ((hq_c 1 0).sub ((hb_c 1).mul (hb_c 0)))
    · exact hr_c.mul ((hq_c 1 1).sub ((hb_c 1).mul (hb_c 1)))
  have hK_curl_Wp : ∀ q ∈ extDomain3 S P H ∩ S.openErgoregion3, ∀ j i : Fin 3,
      pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
        pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
        2 * ((pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q i -
             (pderiv3 i ρ q / ρ q) * covectorLower3 h Z₃ q j) := by
    intro q hq j i
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.2.1
    have hsym_q : ∀ a b : Fin 3, h q b a = h q a b := fun a b => by
      have := congr_fun (congr_fun (hh_symm_erg q hq.2) a) b
      simpa [Matrix.transpose_apply] using this
    have hp_hsym : ∀ k : Fin 3,
        pderiv3 k (fun y => h y j i) q = pderiv3 k (fun y => h y i j) q := by
      intro k
      have hev : (fun y => h y j i) =ᶠ[𝓝 q] (fun y => h y i j) := by
        filter_upwards [S.isOpen_openErgoregion3.mem_nhds hq.2] with y hy
        have := congr_fun (congr_fun (hh_symm_erg y hy) i) j
        simpa [Matrix.transpose_apply] using this
      unfold pderiv3; rw [hev.fderiv_eq]
    have hchr_sym : ∀ s : Fin 3, christoffel3 h q s j i = christoffel3 h q s i j := by
      intro s; unfold christoffel3
      simp only [Fin.sum_univ_three, hp_hsym]; ring
    have hdiff_eq :
        pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
          pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
        covDerivCovec3 h Z₃ q j i - covDerivCovec3 h Z₃ q i j := by
      unfold covDerivCovec3
      simp_rw [hchr_sym]; ring
    have hcov_lower : ∀ a b : Fin 3,
        covDerivCovec3 h Z₃ q a b =
          ∑ m : Fin 3, h q b m * covDerivAlongVec3 h (basisVec3 a) Z₃ q m := by
      intro a b
      have hh_dq : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y => h y k l) q := fun k l =>
        (((hh_cd_Ω k l).contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hZ_dq : ∀ k : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y k) q := fun k =>
        (((hZ₃_kill_W.smooth k).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hp_zeta :
          pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
            ∑ m : Fin 3, (pderiv3 a (fun y => h y b m) q * Z₃ q m +
              h q b m * pderiv3 a (fun y => Z₃ y m) q) := by
        unfold covectorLower3 pderiv3
        have hsum : HasFDerivAt (fun y => ∑ m : Fin 3, h y b m * Z₃ y m)
            (∑ m : Fin 3, (Z₃ q m • fderiv ℝ (fun y => h y b m) q +
              h q b m • fderiv ℝ (fun y => Z₃ y m) q)) q :=
          HasFDerivAt.fun_sum fun m _ => by
            have hm := (hh_dq b m).hasFDerivAt.fun_mul (hZ_dq m).hasFDerivAt
            rw [add_comm] at hm; exact hm
        rw [hsum.fderiv]
        simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hp_h_chr : ∀ m : Fin 3,
          pderiv3 a (fun y => h y b m) q =
            (∑ k : Fin 3, h q b k * christoffel3 h q k a m) +
            (∑ k : Fin 3, h q m k * christoffel3 h q k a b) := by
        intro m
        have h1 : pderiv3 a (fun y => h y b m) q =
            ∑ s : Fin 3, (christoffel3 h q s a b * h q s m +
              christoffel3 h q s a m * h q b s) :=
          pderiv3_quotientMetric3_eq_christoffel_sum S hq.2 a b m
        rw [h1, Finset.sum_add_distrib, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_congr rfl fun k _ => by rw [hsym_q m k]; ring
      unfold covDerivCovec3 covDerivAlongVec3
      rw [hp_zeta]
      unfold covectorLower3
      simp_rw [hp_h_chr]
      fin_cases a <;>
        simp only [basisVec3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, ite_mul, one_mul, zero_mul, Fin.sum_univ_three] <;>
        (rw [hsym_q 1 0, hsym_q 2 0, hsym_q 2 1]; ring)
    have hK_val : ∀ a b : Fin 3,
        covDerivCovec3 h Z₃ q a b =
          (pderiv3 a ρ q / ρ q) * covectorLower3 h Z₃ q b -
          (pderiv3 b ρ q / ρ q) * covectorLower3 h Z₃ q a := by
      intro a b
      have hcov_a : covDerivAlongVec3 h (basisVec3 a) Z₃ q =
          (dirDeriv3 ρ q (basisVec3 a) / ρ q) • Z₃ q -
          (bilinForm3 (h q) (basisVec3 a) (Z₃ q) / ρ q) • gradVec3 h ρ q :=
        hcovZ_Wp q hq (basisVec3 a)
      rw [hcov_lower a b, hcov_a]
      have hdir_a : dirDeriv3 ρ q (basisVec3 a) = pderiv3 a ρ q := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      have hbil_a : bilinForm3 (h q) (basisVec3 a) (Z₃ q) = covectorLower3 h Z₃ q a := by
        unfold bilinForm3 covectorLower3 basisVec3
        simp [Fin.sum_univ_three]
      have hgrad_b : (∑ m : Fin 3, h q b m * gradVec3 h ρ q m) = pderiv3 b ρ q := by
        unfold gradVec3
        have hu : IsUnit (h q).det := hh_det_erg q hq.2
        have hhhinv : ∀ k : Fin 3,
            (∑ m : Fin 3, h q b m * (h q)⁻¹ m k) = if b = k then 1 else 0 := fun k => by
          have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) hu) b) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        have hrw : (∑ m : Fin 3, h q b m * ∑ k : Fin 3, (h q)⁻¹ m k * pderiv3 k ρ q) =
            ∑ k : Fin 3, (∑ m : Fin 3, h q b m * (h q)⁻¹ m k) * pderiv3 k ρ q := by
          simp only [Fin.sum_univ_three]; ring
        rw [hrw]; simp [hhhinv]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdir_a, hbil_a]
      have hlin : (∑ m : Fin 3, h q b m *
          (pderiv3 a ρ q / ρ q * Z₃ q m - covectorLower3 h Z₃ q a / ρ q * gradVec3 h ρ q m)) =
          (pderiv3 a ρ q / ρ q) * (∑ m : Fin 3, h q b m * Z₃ q m) -
          (covectorLower3 h Z₃ q a / ρ q) * (∑ m : Fin 3, h q b m * gradVec3 h ρ q m) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hlin, hgrad_b]; unfold covectorLower3; ring
    rw [hdiff_eq, hK_val j i, hK_val i j]; ring
  have hunder_metric_and_beta : ∀ z ∈ B_z, z 2 < v_S (z 1) →
      (∀ i j : Fin 3, h_fl z i j = h_opt3 z i j) ∧
      pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z) := by
    let U_lt_z : Set Vec3 := {w ∈ B_z | w 2 < v_S (w 1)}
    let W_plus : Set Vec3 := extDomain3 S P H ∩ S.openErgoregion3
    have hWp_open : IsOpen W_plus := hadm.W_open.inter S.isOpen_openErgoregion3
    have hmaps_Ult_Wp : MapsTo Ψ_flow U_lt_z W_plus :=
      fun w ⟨hwB, hw_lt⟩ => ⟨(hBz_under w hwB hw_lt).1, (hU_fl_erg (hmaps_Bz_Ufl hwB)).1⟩
    have hΨ_p0_Ult : ∀ w ∈ U_lt_z, ∀ i : Fin 3,
        pderiv3 0 (fun y => Ψ_flow y i) w = Z₃ (Ψ_flow w) i := by
      intro w ⟨hwB, hw_lt⟩ i
      rw [hΨ_flow_p0 w (hVz0_sub_dom (hBz_sub_Vz0 hwB)) i, (hBz_under w hwB hw_lt).2]
    have hflow_id : ∀ w ∈ U_lt_z,
        (∀ a b : Fin 3, pderiv3 0 (fun y => h_fl y a b) w = 0) ∧
        (pderiv3 1 (fun y => h_fl y 2 0) w - pderiv3 2 (fun y => h_fl y 1 0) w =
          (pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) w / (ρ (Ψ_flow w)) ^ 2) * h_fl w 2 0 -
          (pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) w / (ρ (Ψ_flow w)) ^ 2) * h_fl w 1 0) :=
      fun w hw => flow_pullback_phi_deriv_and_closed_beta hUlt_open hWp_open hmaps_Ult_Wp
        (fun i j => (hh_cd_Ω i j).mono fun q hq => S.Q_sub_Ω₃ hq.2.1)
        (fun i => (hΨ_cd_Bz i).mono inter_subset_left)
        (fun i => (hZ₃_kill_W.smooth i).mono inter_subset_left)
        hρ_cd_Wp (fun q hq => (hρ_props_Wp q hq).1)
        hΨ_p0_Ult (fun q hq => hZ₃_kill_W.killing q hq.1) hK_curl_Wp hw
    have hh_fl_eq_emb0 : ∀ w ∈ U_lt_z, ∀ a b : Fin 3,
        h_fl w a b = h_fl (emb0 (projYS3 w)) a b := by
      intro w ⟨hwB, hw_lt⟩ a b
      have hseg : ∀ ϕ ∈ uIcc 0 (w 0), (![ϕ, w 1, w 2] : Vec3) ∈ U_lt_z := by
        intro ϕ hϕ
        have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ_ϕ) δ_ϕ := ⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩
        have hϕ_Ioo : ϕ ∈ Ioo (-δ_ϕ) δ_ϕ :=
          ⟨lt_of_lt_of_le (lt_min h0_Ioo.1 hwB.1.1) hϕ.1,
           lt_of_le_of_lt hϕ.2 (max_lt h0_Ioo.2 hwB.1.2)⟩
        exact ⟨⟨hϕ_Ioo, hwB.2.1, hwB.2.2⟩, hw_lt⟩
      have hconst : ∀ ϕ ∈ uIcc 0 (w 0),
          HasDerivAt (fun r => h_fl ![r, w 1, w 2] a b) 0 ϕ := by
        intro ϕ hϕ
        have hw_ϕ : (![ϕ, w 1, w 2] : Vec3) ∈ B_z := (hseg ϕ hϕ).1
        have hd_fl : DifferentiableAt ℝ (fun y => h_fl y a b) ![ϕ, w 1, w 2] :=
          (((hh_fl_cd a b).contDiffAt (hBz_open.mem_nhds hw_ϕ)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hl : ∀ j : Fin 3,
            HasDerivAt (fun r => (![r, w 1, w 2] : Vec3) j) (basisVec3 0 j) ϕ := by
          intro j; fin_cases j
          · simpa [basisVec3] using hasDerivAt_id' ϕ
          · simpa [basisVec3] using hasDerivAt_const ϕ (w 1)
          · simpa [basisVec3] using hasDerivAt_const ϕ (w 2)
        have hc := hasDerivAt_comp_vec3 hd_fl hl
        have hdd : dirDeriv3 (fun y => h_fl y a b) ![ϕ, w 1, w 2] (basisVec3 0) =
            pderiv3 0 (fun y => h_fl y a b) ![ϕ, w 1, w 2] := by
          unfold dirDeriv3 basisVec3; simp [ite_mul]
        rw [hdd, (hflow_id _ (hseg ϕ hϕ)).1 a b] at hc
        exact hc
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => h_fl ![r, w 1, w 2] a b) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun ϕ hϕ => (hconst ϕ hϕ).hasDerivWithinAt)
        (fun _ _ => by simp) (convex_uIcc 0 (w 0)) right_mem_uIcc left_mem_uIcc
      simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
      have hw_eta : (![w 0, w 1, w 2] : Vec3) = w := by ext i; fin_cases i <;> rfl
      have he_eta : (![(0 : ℝ), w 1, w 2] : Vec3) = emb0 (projYS3 w) := by
        ext i; fin_cases i <;> rfl
      rw [hw_eta, he_eta] at hmvt
      exact hmvt.symm
    have hh_fl_eq_opt_Ult : ∀ w ∈ U_lt_z, h_fl w = h_opt3 w := by
      intro w hw
      ext a b
      rw [hh_fl_eq_emb0 w hw a b, hopt_at_zero_phi (projYS3 w) ⟨hw.1.2.1, hw.1.2.2⟩]
      rfl
    intro z hz hlt
    refine ⟨fun i j => by rw [hh_fl_eq_opt_Ult z ⟨hz, hlt⟩], ?_⟩
    let p := projYS3 z
    have hp_U2 : p ∈ U₂ := ⟨hz.2.1, hz.2.2⟩
    let z₀ : Vec3 := emb0 p
    have hz₀_Ult : z₀ ∈ U_lt_z :=
      ⟨hmaps_U₂_Bz hp_U2, by dsimp [z₀, emb0, p, projYS3]; exact hlt⟩
    have hcurl := (hflow_id z₀ hz₀_Ult).2
    have hev20 : (fun y => h_fl y 2 0) =ᶠ[𝓝 z₀]
        fun y => -ρ_sq (projYS3 y) * β_fl 1 (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      rw [hh_fl_eq_opt_Ult y hy]; rfl
    have hev10 : (fun y => h_fl y 1 0) =ᶠ[𝓝 z₀]
        fun y => -ρ_sq (projYS3 y) * β_fl 0 (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      rw [hh_fl_eq_opt_Ult y hy]; rfl
    have hev_ρ2 : (fun y => (ρ (Ψ_flow y)) ^ 2) =ᶠ[𝓝 z₀]
        fun y => ρ_sq (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      have h00 : h_fl y 0 0 = -ρ_sq (projYS3 y) := by
        rw [hh_fl_eq_opt_Ult y hy]; rfl
      have hbu := hBz_under y hy.1 hy.2
      have hy_dom : y ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hy.1)
      have hq00 : h_fl y 0 0 = quadForm3 (h (Ψ_flow y)) (Z₃ (Ψ_flow y)) := by
        unfold h_fl pullbackMetric3 quadForm3 bilinForm3
        have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow y i 0 = Z₃ (Ψ_flow y) i := by
          intro i; rw [← hbu.2]; exact hΨ_flow_p0 y hy_dom i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
      rw [hq00, (hρ_props_Wp (Ψ_flow y) ⟨hbu.1, (hU_fl_erg (hmaps_Bz_Ufl hy.1)).1⟩).2.1] at h00
      linarith
    have hp_proj0 : projYS3 z₀ = p := by ext a; fin_cases a <;> rfl
    have hρ_dp : DifferentiableAt ℝ ρ_sq p :=
      ((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hp_U2)).of_le (by simp)).differentiableAt one_ne_zero
    have hβ_dp : ∀ a : Fin 2, DifferentiableAt ℝ (β_fl a) p := fun a =>
      (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hp_U2)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp1_20 : pderiv3 1 (fun y => h_fl y 2 0) z₀ =
        -(pderiv2 0 ρ_sq p * β_fl 1 p + ρ_sq p * pderiv2 0 (β_fl 1) p) := by
      have h1 : pderiv3 1 (fun y => h_fl y 2 0) z₀ =
          pderiv3 1 (fun y => (fun w => -ρ_sq w * β_fl 1 w) (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev20.fderiv_eq]
      rw [h1]
      have hd_prod : DifferentiableAt ℝ (fun w => -ρ_sq w * β_fl 1 w) (projYS3 z₀) := by
        rw [hp_proj0]; exact hρ_dp.neg.mul (hβ_dp 1)
      rw [(pderiv3_comp_projYS3 hd_prod).2.1, hp_proj0]
      unfold pderiv2
      have hm : HasFDerivAt (fun w => -ρ_sq w * β_fl 1 w)
          ((-ρ_sq p) • fderiv ℝ (β_fl 1) p + β_fl 1 p • (-fderiv ℝ ρ_sq p)) p :=
        (hρ_dp.hasFDerivAt.fun_neg).fun_mul (hβ_dp 1).hasFDerivAt
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hp2_10 : pderiv3 2 (fun y => h_fl y 1 0) z₀ =
        -(pderiv2 1 ρ_sq p * β_fl 0 p + ρ_sq p * pderiv2 1 (β_fl 0) p) := by
      have h1 : pderiv3 2 (fun y => h_fl y 1 0) z₀ =
          pderiv3 2 (fun y => (fun w => -ρ_sq w * β_fl 0 w) (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev10.fderiv_eq]
      rw [h1]
      have hd_prod : DifferentiableAt ℝ (fun w => -ρ_sq w * β_fl 0 w) (projYS3 z₀) := by
        rw [hp_proj0]; exact hρ_dp.neg.mul (hβ_dp 0)
      rw [(pderiv3_comp_projYS3 hd_prod).2.2, hp_proj0]
      unfold pderiv2
      have hm : HasFDerivAt (fun w => -ρ_sq w * β_fl 0 w)
          ((-ρ_sq p) • fderiv ℝ (β_fl 0) p + β_fl 0 p • (-fderiv ℝ ρ_sq p)) p :=
        (hρ_dp.hasFDerivAt.fun_neg).fun_mul (hβ_dp 0).hasFDerivAt
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hp1_ρ2 : pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ = pderiv2 0 ρ_sq p := by
      have h1 : pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ =
          pderiv3 1 (fun y => ρ_sq (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev_ρ2.fderiv_eq]
      rw [h1, (pderiv3_comp_projYS3 (by rwa [hp_proj0])).2.1, hp_proj0]
    have hp2_ρ2 : pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ = pderiv2 1 ρ_sq p := by
      have h1 : pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ =
          pderiv3 2 (fun y => ρ_sq (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev_ρ2.fderiv_eq]
      rw [h1, (pderiv3_comp_projYS3 (by rwa [hp_proj0])).2.2, hp_proj0]
    have hv_ρ2 : (ρ (Ψ_flow z₀)) ^ 2 = ρ_sq p := by
      simpa [hp_proj0] using hev_ρ2.self_of_nhds
    have hv20 : h_fl z₀ 2 0 = -ρ_sq p * β_fl 1 p := by
      simpa [hp_proj0] using hev20.self_of_nhds
    have hv10 : h_fl z₀ 1 0 = -ρ_sq p * β_fl 0 p := by
      simpa [hp_proj0] using hev10.self_of_nhds
    rw [hp1_20, hp2_10, hp1_ρ2, hp2_ρ2, hv_ρ2, hv20, hv10] at hcurl
    have hρp_ne : ρ_sq p ≠ 0 := ne_of_gt (hρ_sq_pos p hp_U2)
    have hmul : ρ_sq p * (pderiv2 0 (β_fl 1) p - pderiv2 1 (β_fl 0) p) = 0 := by
      field_simp [hρp_ne] at hcurl
      linear_combination -hcurl
    change pderiv2 0 (β_fl 1) p = pderiv2 1 (β_fl 0) p
    rcases mul_eq_zero.mp hmul with h0 | hdiff
    · exact False.elim (hρp_ne h0)
    · exact sub_eq_zero.mp hdiff
  have hmetric_chr_beta_on_le : ∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
      h_fl z = h_opt3 z ∧
      (∀ k a b : Fin 3, christoffel3 h_fl z k a b = christoffel3 h_opt3 z k a b) ∧
      pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z) := by
    intro z hz hz_le
    have hall_ij : ∀ i j : Fin 3,
        h_fl z i j = h_opt3 z i j ∧
        ∀ c : Fin 3, pderiv3 c (fun w => h_fl w i j) z = pderiv3 c (fun w => h_opt3 w i j) z := by
      intro i j
      have hres := eq_and_pderiv3_eq_on_le_of_lt hv_S_cont (hh_fl_cd i j) (hh_opt3_cd i j)
        (fun w hw0 hw1 hw2 hw_lt => (hunder_metric_and_beta w ⟨hw0, hw1, hw2⟩ hw_lt).1 i j)
        hz.1 hz.2.1 hz.2.2 hz_le
      exact ⟨hres.1, hres.2.1⟩
    have hmat_eq : h_fl z = h_opt3 z := Matrix.ext fun i j => (hall_ij i j).1
    refine ⟨hmat_eq, fun k a b => ?_, ?_⟩
    · unfold christoffel3
      rw [hmat_eq]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hall_ij b l).2 a, (hall_ij a l).2 b, (hall_ij a b).2 l]
    · have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) projYS3 := by
        refine contDiff_pi.mpr fun a => ?_
        fin_cases a
        · exact (coordCLM3 1).contDiff
        · exact (coordCLM3 2).contDiff
      have hmaps_proj : MapsTo projYS3 B_z U₂ := fun w hw => ⟨hw.2.1, hw.2.2⟩
      have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv2 0 (β_fl 1) (projYS3 w)) B_z :=
        (contDiffOn_pderiv2_top 0 hU₂_open (hβ_fl_cd 1)).comp hproj_cd.contDiffOn hmaps_proj
      have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv2 1 (β_fl 0) (projYS3 w)) B_z :=
        (contDiffOn_pderiv2_top 1 hU₂_open (hβ_fl_cd 0)).comp hproj_cd.contDiffOn hmaps_proj
      exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hc1 hc2
        (fun w hw0 hw1 hw2 hw_lt => (hunder_metric_and_beta w ⟨hw0, hw1, hw2⟩ hw_lt).2)
        hz.1 hz.2.1 hz.2.2 hz_le).1
  obtain ⟨r_conv, hr_conv_pos, hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂, hconv_geod⟩ :=
    optical_flow_chart_short_geod_convexity4 hε₀ hfam hδ_ϕ_pos hr_y_pos hr_s_pos
      (fun z hz => (hU_fl_erg (hmaps_Bz_Ufl hz)).1) hΨ_cd_Bz
      (fun z hz => hdet_Vz0 z (hBz_sub_Vz0 hz)) hv_S_cont
      (fun z hz hlt => (hBz_under z hz hlt).1) hBz_graph
      hρ_sq_cd hρ_sq_pos hβ_fl_cd hq_opt_cd hq_opt_symm hq_opt_det hq_opt_posDef
      hmetric_chr_beta_on_le
  refine ⟨U_fl, Z₃_tilde, ρ_tilde, R₂, α_y, α_s, δ_ϕ, r_y, r_s, r_conv,
    Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt,
    hU_fl_open, hq0_Ufl, hU_fl_erg, hZ₃_cd_Ufl, hρ_tilde_cd_Ufl,
    fun q hq => hρ_tilde_props_W₁ q (hU_fl_sub_W1 hq),
    hR₂tR₂, hδ_ϕ_pos, hr_y_pos, hr_s_pos, hr_conv_pos,
    hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂,
    fun _ => rfl, hv_S_0, hv_S_abs, hv_S_lip, hv_S_semiconv,
    hΨ_cd_Bz,
    fun i => (hΨ_inv_cd0 i).mono inter_subset_left,
    hmaps_Bz_Ufl, hmaps_Ufl_Bz,
    fun z hz => hleft_0 z (hBz_sub_Vz0 hz),
    fun q hq => hright_0 q hq.1,
    fun z hz => hdet_Vz0 z (hBz_sub_Vz0 hz),
    hΨ_flow_0, hΨ_inv_q0,
    fun z hz i => hΨ_flow_p0 z (hVz0_sub_dom (hBz_sub_Vz0 hz)) i,
    hjac_0_col1, hjac_0_col2, horth_col1, horth_col2,
    hBz_under, hBz_graph, hBz_pointed, hcov334_on_le,
    hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hβ_fl_00, hβ_fl_10,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef,
    hmetric_chr_beta_on_le, hconv_geod⟩

end TruthMines.DegenerateErgoregionKillingExtension
