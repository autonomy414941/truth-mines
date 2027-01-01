module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.NoS1Collar
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.HorizonEquivariant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Horizon Orbit Interval, Smooth Meridian Data, and Equivariant `TorusGluedSpace` Homeomorphism

Proves the complete smooth and topological structure of the compact connected 3D horizon
cross-section `(S.H, gH S)` under the effective bi-axial `U(1)²`-action `axialH S`:

1. **Orbit space `BH S = S.H / U(1)²` and complete orthogonal geodesics**:
   `ΦH₁ S, ΦH₂ S` are smooth Killing fields of `(S.H, gH S)`. Every maximal unit-speed geodesic
   `γ : ℝ → S.H` orthogonal to `(ΦH₁ S, ΦH₂ S)` is complete (`geodesicComplete_H`), remains
   unit-speed and orthogonal to `(ΦH₁ S, ΦH₂ S)` everywhere (`maximalGeodesic_energy`,
   `maximalGeodesic_clairaut`), agrees locally with `HorizonRegularChart.sliceMap` at regular
   points and `HorizonPoleChart.sliceMap` at poles (giving global `π`-rotation reflection),
   and projects surjectively onto `BH S`.
2. **Elimination of pole-free `S¹` horizon quotients**:
   If every point of `S.H` were regular, `BH S ≃ S¹` and `S.sliceCollar` would produce an
   embedded `S¹`-boundary collar in `BAll S`, contradicting `no_s1_boundary_collar`.
3. **Smooth meridian data (`exists_horizonMeridianRaw`)**:
   Starting from a pole `γ₁ 0` with primitive circle stabilizer `vL`, compactness of `BH S`
   forces a smallest positive pole time `L_H > 0` with primitive stabilizer `vR`, and
   `horizon_regular_stab_trivial` rules out self-identification, yielding `[0, L_H] ≃ₜ BH S`
   and a full `HorizonMeridianData S vL vR`.
4. **Combinators and equivariant homeomorphism (`horizonHomeo_of_meridian`)**:
   Sign-flip (`.negLeft`, `.negRight`) and reversal (`.reverse`) combinators on
   `HorizonMeridianData`, plus the `U(1)²`-equivariant homeomorphism
   `S.H ≃ₜ TorusGluedSpace vL vR` via `Bridges.equivariant_homeomorph_of_global_section`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

noncomputable section

/-! ## Section 1: Horizon `U(1)²` Quotient and Complete Orthogonal Geodesics -/

section HorizonGeodesics

/-- The `U(1)²`-action on the compact 3D horizon cross-section `S.H`. -/
def horizonAction (S : SmoothVacuumBlackHoleExterior) : TorusActionSpec S.H where
  act := axialH S
  act_zero := axialH_zero S
  act_add := axialH_add S
  act_per₁ := axialH_period₁ S
  act_per₂ := axialH_period₂ S
  act_cont := (axialH_smooth S).continuous

/-- The compact connected Hausdorff 1D orbit space `S.H / U(1)²`. -/
abbrev BH (S : SmoothVacuumBlackHoleExterior) : Type := (horizonAction S).Quot

/-- Orbit quotient map `S.H → BH S`. -/
def qH (S : SmoothVacuumBlackHoleExterior) : S.H → BH S := (horizonAction S).proj

instance instT2BH (S : SmoothVacuumBlackHoleExterior) : T2Space (BH S) :=
  (horizonAction S).t2Space_quot

instance instConnectedBH (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace (BH S) :=
  (horizonAction S).connectedSpace_quot

instance instCompactBH (S : SmoothVacuumBlackHoleExterior) : CompactSpace (BH S) :=
  Quotient.compactSpace

theorem qH_axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    qH S (axialH S θ₁ θ₂ q) = qH S q :=
  (horizonAction S).proj_act θ₁ θ₂ q

theorem qH_eq_iff (S : SmoothVacuumBlackHoleExterior) (q₁ q₂ : S.H) :
    qH S q₁ = qH S q₂ ↔ ∃ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q₁ = q₂ :=
  (horizonAction S).proj_eq_iff q₁ q₂

/-- `ΦH₁ S` is smooth and Killing for `(gH S, DH S)`. -/
theorem ΦH₁_smooth_and_killing (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3).tangent ∞ (T% (ΦH₁ S)) ∧
    ∀ (q : S.H) (v : TangentSpace 𝓘(ℝ, Vec3) q),
      (gH S).form q (DH S (ΦH₁ S) q v) v = 0 :=
  killing_of_isometry_flow (gH S) (DH_compatible S) (DH_torsion S)
    (fun θ q => axialH S θ 0 q)
    ((axialH_smooth S).comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
    (axialH_zero S)
    (fun θ q u v => axialH_isom S θ 0 q u v)

/-- `ΦH₂ S` is smooth and Killing for `(gH S, DH S)`. -/
theorem ΦH₂_smooth_and_killing (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3).tangent ∞ (T% (ΦH₂ S)) ∧
    ∀ (q : S.H) (v : TangentSpace 𝓘(ℝ, Vec3) q),
      (gH S).form q (DH S (ΦH₂ S) q v) v = 0 :=
  killing_of_isometry_flow (gH S) (DH_compatible S) (DH_torsion S)
    (fun θ q => axialH S 0 θ q)
    ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
    (axialH_zero S)
    (fun θ q u v => axialH_isom S 0 θ q u v)

/-- Time-shift invariance for complete maximal geodesics on `(S.H, gH S)`. -/
theorem maximalGeodesic_shift_H (S : SmoothVacuumBlackHoleExterior)
    (u₀ : TangentBundle 𝓘(ℝ, Vec3) S.H) (t₀ s : ℝ) :
    maximalGeodesic (DH S) (DH_smooth S)
      (tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) u₀) t₀) s =
    maximalGeodesic (DH S) (DH_smooth S) u₀ (t₀ + s) := by
  let γ := maximalGeodesic (DH S) (DH_smooth S) u₀
  have hdom : geodesicTimeDomain (DH S) (DH_smooth S) u₀ = Set.univ := geodesicComplete_H S u₀
  have hgeo : IsGeodesicOn (DH S) γ Set.univ := by
    simpa [hdom] using (maximalGeodesic_spec (DH S) (DH_smooth S) u₀).1
  let η : ℝ → S.H := γ ∘ (fun r : ℝ => 1 * r + t₀)
  have hgeo_η : IsGeodesicOn (DH S) η Set.univ :=
    hgeo.affine_comp isOpen_univ isOpen_univ 1 t₀ (fun _ _ => trivial)
  have h0 : (1 : ℝ) * 0 + t₀ = t₀ := by ring
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ (1 * (0 : ℝ) + t₀) :=
    (hgeo.1.contMDiffAt (isOpen_univ.mem_nhds trivial)).mdifferentiableAt (by simp)
  have hvel : curveVelocity (I := 𝓘(ℝ, Vec3)) η 0 = curveVelocity (I := 𝓘(ℝ, Vec3)) γ t₀ := by
    have h1 := curveVelocity_affine_comp (a := 1) (b := t₀) (t := 0) hmd
    have h1' : curveVelocity (I := 𝓘(ℝ, Vec3)) η 0 = curveVelocity (I := 𝓘(ℝ, Vec3)) γ (1 * (0 : ℝ) + t₀) := by
      simpa [η, one_smul] using h1
    rw [h1', h0]
  have hinit : tangentLift (E := Vec3) η 0 = tangentLift (E := Vec3) γ t₀ :=
    TotalSpace.ext (by change γ (1 * (0 : ℝ) + t₀) = γ t₀; rw [h0]) (heq_of_eq hvel)
  have hmax : maximalGeodesic (DH S) (DH_smooth S) (tangentLift (E := Vec3) γ t₀) s = η s :=
    (maximalGeodesic_maximal (DH S) (DH_smooth S) (tangentLift (E := Vec3) γ t₀)
      isOpen_univ ordConnected_univ trivial hgeo_η hinit).2 (Set.mem_univ s)
  simpa [η, one_mul, add_comm] using hmax

/-- The exponential along any complete geodesic on `S.H` equals its time shift. -/
theorem exponential_along_geodesic_H (S : SmoothVacuumBlackHoleExterior)
    (u₀ : TangentBundle 𝓘(ℝ, Vec3) S.H) (t₀ s : ℝ) :
    exponential (DH S) (DH_smooth S)
      (TotalSpace.mk' Vec3 (maximalGeodesic (DH S) (DH_smooth S) u₀ t₀)
        (s • curveVelocity (I := 𝓘(ℝ, Vec3)) (maximalGeodesic (DH S) (DH_smooth S) u₀) t₀)) =
    maximalGeodesic (DH S) (DH_smooth S) u₀ (t₀ + s) := by
  let u₁ := tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) u₀) t₀
  have hrad := (exponential_radial (DH S) (DH_smooth S) u₁
    (t := s) (by rw [geodesicComplete_H]; trivial)).2
  exact hrad.trans (maximalGeodesic_shift_H S u₀ t₀ s)

/-- Uniqueness of complete geodesics on `S.H` under `axialH`: if `axialH θ₁ θ₂` sends
`(γ t₁, γ' t₁)` to `(γ t₂, σ • γ' t₂)`, then `axialH θ₁ θ₂ (γ (t₁ + s)) = γ (t₂ + σ * s)` for all `s`. -/
theorem axialH_geodesic_eq_shift (S : SmoothVacuumBlackHoleExterior)
    (u₀ : TangentBundle 𝓘(ℝ, Vec3) S.H) {θ₁ θ₂ t₁ t₂ σ : ℝ}
    (hpt : axialH S θ₁ θ₂ (maximalGeodesic (DH S) (DH_smooth S) u₀ t₁) =
      maximalGeodesic (DH S) (DH_smooth S) u₀ t₂)
    (hvel : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂)
        (maximalGeodesic (DH S) (DH_smooth S) u₀ t₁)
        (curveVelocity (I := 𝓘(ℝ, Vec3)) (maximalGeodesic (DH S) (DH_smooth S) u₀) t₁) =
      (tangentSpaceCast 𝓘(ℝ, Vec3) _ _).symm
        (σ • curveVelocity (I := 𝓘(ℝ, Vec3)) (maximalGeodesic (DH S) (DH_smooth S) u₀) t₂))
    (s : ℝ) :
    axialH S θ₁ θ₂ (maximalGeodesic (DH S) (DH_smooth S) u₀ (t₁ + s)) =
      maximalGeodesic (DH S) (DH_smooth S) u₀ (t₂ + σ * s) := by
  let γ := maximalGeodesic (DH S) (DH_smooth S) u₀
  let u₁ := tangentLift (E := Vec3) γ t₁
  let u₂ := tangentLift (E := Vec3) γ t₂
  have hnat := (axialH_geodesic_naturality S θ₁ θ₂).2.1 u₁ (t := s) (by rw [geodesicComplete_H]; trivial)
  have htmap : tangentMap 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialHHomeo S θ₁ θ₂) u₁ = scaleVector σ u₂ := by
    refine TotalSpace.ext hpt ?_
    change HEq (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) (γ t₁) (curveVelocity (I := 𝓘(ℝ, Vec3)) γ t₁))
      (σ • curveVelocity (I := 𝓘(ℝ, Vec3)) γ t₂)
    rw [hvel]
    rcases hpt with _
    -- Transport HEq across `tangentSpaceCast`
    have hcast : ∀ {a b : S.H} (hab : a = b) (v : TangentSpace 𝓘(ℝ, Vec3) b),
        HEq ((tangentSpaceCast 𝓘(ℝ, Vec3) a b).symm v) v := by
      rintro a _ rfl v; rfl
    exact hcast hpt _
  calc axialH S θ₁ θ₂ (γ (t₁ + s))
      = axialH S θ₁ θ₂ (maximalGeodesic (DH S) (DH_smooth S) u₁ s) := by
          rw [maximalGeodesic_shift_H]
    _ = maximalGeodesic (DH S) (DH_smooth S) (scaleVector σ u₂) s := by
          rw [← htmap, hnat]
    _ = maximalGeodesic (DH S) (DH_smooth S) u₂ (σ * s) := by
          exact maximalGeodesic_rescale (DH S) (DH_smooth S) σ u₂ (t := s)
            (by rw [geodesicComplete_H]; trivial)
    _ = γ (t₂ + σ * s) := maximalGeodesic_shift_H S u₀ t₂ (σ * s)

/-- Helper: any two unit vectors in `Plane` are related by a `rotPlane` rotation; more generally
any `w : Plane` is a `rotPlane` image of `(‖w‖, 0)` scaled from a unit vector `(a, b)`. -/
private theorem rotPlane_exists_of_unit {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (w : Plane) :
    ∃ θ : ℝ, rotPlane θ (Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * a, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * b) = w := by
  set r : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  by_cases hr : r = 0
  · refine ⟨0, ?_⟩
    have hw0 : w.1 ^ 2 + w.2 ^ 2 = 0 := by
      have hsq : r ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2))
      rw [hr] at hsq; linarith
    have hw1 : w.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    have hw2 : w.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    rw [hr, zero_mul, zero_mul, rotPlane_zero]; exact Prod.ext hw1.symm hw2.symm
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    let c : ℝ := (w.1 * a + w.2 * b) / r
    let s : ℝ := (w.2 * a - w.1 * b) / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; field_simp [hr_pos.ne']
      nlinarith [hab, hr_sq]
    let z : ℂ := ⟨c, s⟩
    have hz_norm : ‖z‖ = 1 := by
      have hnsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z]; nlinarith [hcs]
      nlinarith [norm_nonneg z]
    refine ⟨Complex.arg z, ?_⟩
    have hdecomp := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hdecomp
    have hcos : Real.cos (Complex.arg z) = c := by
      have hre := congrArg Complex.re hdecomp
      simpa only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero] using hre
    have hsin : Real.sin (Complex.arg z) = s := by
      have him := congrArg Complex.im hdecomp
      simpa only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] using him
    dsimp only [rotPlane]
    rw [hcos, hsin]
    ext
    · dsimp only [c, s]; field_simp [hr_pos.ne']; linear_combination w.1 * hab
    · dsimp only [c, s]; field_simp [hr_pos.ne']; linear_combination w.2 * hab

/-- Helper: at a regular horizon point `q`, any unit vector `v ⊥ ΦH₁, ΦH₂` equals `± R.e_n`. -/
theorem horizon_regular_orth_unit_eq_pm {S : SmoothVacuumBlackHoleExterior} {q : S.H}
    (hreg : IsRegularH S q) (R : HorizonRegularChart S q)
    {v : TangentSpace 𝓘(ℝ, Vec3) q}
    (hv_unit : (gH S).form q v v = 1)
    (hv_o1 : (gH S).form q v (ΦH₁ S q) = 0)
    (hv_o2 : (gH S).form q v (ΦH₂ S q) = 0) :
    v = R.e_n ∨ v = -R.e_n := by
  let B := (gH S).form q
  let c : ℝ := B v R.e_n
  let w : TangentSpace 𝓘(ℝ, Vec3) q := v - c • R.e_n
  have hw_o1 : B w (ΦH₁ S q) = 0 := by
    simp only [w, B, map_sub, map_smul, sub_apply, _root_.smul_apply,
      smul_eq_mul, hv_o1, R.e_n_orth₁, mul_zero, sub_self]
  have hw_o2 : B w (ΦH₂ S q) = 0 := by
    simp only [w, B, map_sub, map_smul, sub_apply, _root_.smul_apply,
      smul_eq_mul, hv_o2, R.e_n_orth₂, mul_zero, sub_self]
  have hw_on : B w R.e_n = 0 := by
    simp only [w, B, map_sub, map_smul, sub_apply, _root_.smul_apply,
      smul_eq_mul, R.e_n_unit, mul_one, c, sub_self]
  -- `{ΦH₁ S q, ΦH₂ S q, R.e_n}` is linearly independent in the 3D space `T_q S.H`, hence spans it!
  let L : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Vec3) q :=
    { toFun := fun a => a 0 • ΦH₁ S q + a 1 • ΦH₂ S q + a 2 • R.e_n
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha2 : a 2 = 0 := by
      have h := congrArg (fun z => B R.e_n z) ha
      simp only [L, B, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_zero, smul_eq_mul,
        R.e_n_orth₁, R.e_n_orth₂, R.e_n_unit, mul_zero, zero_add, mul_one] at h
      exact h
    have ha01 : a 0 • ΦH₁ S q + a 1 • ΦH₂ S q = 0 := by
      simpa [L, ha2] using ha
    have h01 := hreg ![a 0, a 1] ha01
    ext i; fin_cases i
    · exact congrFun h01 0
    · exact congrFun h01 1
    · exact ha2
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
    change Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3
    simp
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj
  have hw_zero : w = 0 := by
    by_contra hne
    have hpos : 0 < B w w := gH_pos S q hne
    obtain ⟨a, ha⟩ := hL_surj w
    have hBw : B w w = 0 := by
      conv_lhs => arg 2; rw [← ha]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
        hw_o1, hw_o2, hw_on, mul_zero, add_zero]
    linarith
  have hv_eq : v = c • R.e_n := sub_eq_zero.mp hw_zero
  have hc2 : c ^ 2 = 1 := by
    have h1 := hv_unit
    rw [hv_eq] at h1
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, R.e_n_unit, mul_one] at h1
    nlinarith
  rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
  · left; rw [hv_eq, hc1, one_smul]
  · right; rw [hv_eq, hcm1, neg_one_smul]

/-- Helper: at a horizon pole `q` with chart `P : HorizonPoleChart S q v`, any unit vector
`w ⊥ ΦH₁, ΦH₂` is a unit linear combination `a • P.e₁ + b • P.e₂` (`a² + b² = 1`). -/
theorem horizon_pole_orth_unit_decomp {S : SmoothVacuumBlackHoleExterior} {q : S.H} {v : ℤ × ℤ}
    (P : HorizonPoleChart S q v) {w : TangentSpace 𝓘(ℝ, Vec3) q}
    (hw_unit : (gH S).form q w w = 1)
    (hw_o1 : (gH S).form q w (ΦH₁ S q) = 0)
    (hw_o2 : (gH S).form q w (ΦH₂ S q) = 0) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ w = a • P.e₁ + b • P.e₂ := by
  let B := (gH S).form q
  let Xu : TangentSpace 𝓘(ℝ, Vec3) q := (P.u.1 : ℝ) • ΦH₁ S q + (P.u.2 : ℝ) • ΦH₂ S q
  have hXu_ne : Xu ≠ 0 := P.u_nonzero
  have hXu_pos : 0 < B Xu Xu := gH_pos S q hXu_ne
  let a : ℝ := B w P.e₁
  let b : ℝ := B w P.e₂
  let r : TangentSpace 𝓘(ℝ, Vec3) q := w - (a • P.e₁ + b • P.e₂)
  have hr_o1 : B r P.e₁ = 0 := by
    simp only [r, B, map_sub, map_add, map_smul, sub_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, P.e₁_unit, (gH S).symmetric q P.e₂ P.e₁, P.e₁₂_orth,
      mul_one, mul_zero, add_zero, a, sub_self]
  have hr_o2 : B r P.e₂ = 0 := by
    simp only [r, B, map_sub, map_add, map_smul, sub_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, P.e₂_unit, P.e₁₂_orth, mul_one, mul_zero, zero_add, b, sub_self]
  have hr_ou : B r Xu = 0 := by
    have hwo : B w Xu = 0 := by simp [Xu, B, hw_o1, hw_o2]
    have he1o : B P.e₁ Xu = 0 := by simp [Xu, B, P.e₁_orth₁, P.e₁_orth₂]
    have he2o : B P.e₂ Xu = 0 := by simp [Xu, B, P.e₂_orth₁, P.e₂_orth₂]
    simp only [r, B, map_sub, map_add, map_smul, sub_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hwo, he1o, he2o, mul_zero, add_zero, sub_self]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Vec3) q :=
    { toFun := fun c => c 0 • Xu + c 1 • P.e₁ + c 2 • P.e₂
      map_add' := fun c d => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun k c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have he1u : (gH S).form q P.e₁ Xu = 0 := by simp [Xu, P.e₁_orth₁, P.e₁_orth₂]
    have he2u : (gH S).form q P.e₂ Xu = 0 := by simp [Xu, P.e₂_orth₁, P.e₂_orth₂]
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun z => B Xu z) hc
      simp only [L, B, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_zero, smul_eq_mul,
        (gH S).symmetric q Xu P.e₁, (gH S).symmetric q Xu P.e₂, he1u, he2u, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hXu_pos.ne'
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun z => B P.e₁ z) hc
      simp only [L, B, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_zero, smul_eq_mul,
        he1u, P.e₁_unit, P.e₁₂_orth, mul_zero, zero_add, add_zero, mul_one] at h
      exact h
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun z => B P.e₂ z) hc
      simp only [L, B, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_zero, smul_eq_mul,
        he2u, (gH S).symmetric q P.e₂ P.e₁, P.e₁₂_orth, P.e₂_unit, mul_zero, zero_add, mul_one] at h
      exact h
    ext i; fin_cases i <;> assumption
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
    change Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3; simp
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj
  have hr_zero : r = 0 := by
    by_contra hne
    have hpos : 0 < B r r := gH_pos S q hne
    obtain ⟨c, hc⟩ := hL_surj r
    have hBr : B r r = 0 := by
      conv_lhs => arg 2; rw [← hc]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
        hr_ou, hr_o1, hr_o2, mul_zero, add_zero]
    linarith
  have hw_eq : w = a • P.e₁ + b • P.e₂ := sub_eq_zero.mp hr_zero
  refine ⟨a, b, ?_, hw_eq⟩
  have h1 := hw_unit
  rw [hw_eq] at h1
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    P.e₁_unit, P.e₂_unit, P.e₁₂_orth, (gH S).symmetric q P.e₂ P.e₁] at h1
  nlinarith

/-- Bundled complete unit-speed orthogonal geodesic on `(S.H, gH S)`. -/
structure OrthHorizonGeodesic (S : SmoothVacuumBlackHoleExterior) where
  u₀ : TangentBundle 𝓘(ℝ, Vec3) S.H
  unit_init : (gH S).form u₀.1 u₀.2 u₀.2 = 1
  orth₁_init : (gH S).form u₀.1 u₀.2 (ΦH₁ S u₀.1) = 0
  orth₂_init : (gH S).form u₀.1 u₀.2 (ΦH₂ S u₀.1) = 0

namespace OrthHorizonGeodesic

variable {S : SmoothVacuumBlackHoleExterior} (G : OrthHorizonGeodesic S)

def γ (t : ℝ) : S.H := maximalGeodesic (DH S) (DH_smooth S) G.u₀ t

def vel (t : ℝ) : TangentSpace 𝓘(ℝ, Vec3) (G.γ t) :=
  curveVelocity (I := 𝓘(ℝ, Vec3)) G.γ t

theorem γ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ G.γ := by
  have hdom := geodesicComplete_H S G.u₀
  have hgeo := (maximalGeodesic_spec (DH S) (DH_smooth S) G.u₀).1
  rw [hdom] at hgeo
  exact contMDiffOn_univ.mp hgeo.1

theorem γ_zero : G.γ 0 = G.u₀.1 := by
  have h := congrArg Bundle.TotalSpace.proj (maximalGeodesic_initial (DH S) (DH_smooth S) G.u₀)
  exact h

theorem unit_speed (t : ℝ) : (gH S).form (G.γ t) (G.vel t) (G.vel t) = 1 :=
  (maximalGeodesic_energy (gH S) (DH_smooth S) (DH_compatible S) G.u₀
    (by rw [geodesicComplete_H]; trivial)).trans G.unit_init

theorem orth₁ (t : ℝ) : (gH S).form (G.γ t) (G.vel t) (ΦH₁ S (G.γ t)) = 0 := by
  have ⟨hsm, hkill⟩ := ΦH₁_smooth_and_killing S
  rw [(gH S).symmetric]
  exact (maximalGeodesic_clairaut (gH S) (DH_smooth S) (DH_compatible S) hsm hkill G.u₀
    (by rw [geodesicComplete_H]; trivial)).trans (by rw [(gH S).symmetric]; exact G.orth₁_init)

theorem orth₂ (t : ℝ) : (gH S).form (G.γ t) (G.vel t) (ΦH₂ S (G.γ t)) = 0 := by
  have ⟨hsm, hkill⟩ := ΦH₂_smooth_and_killing S
  rw [(gH S).symmetric]
  exact (maximalGeodesic_clairaut (gH S) (DH_smooth S) (DH_compatible S) hsm hkill G.u₀
    (by rw [geodesicComplete_H]; trivial)).trans (by rw [(gH S).symmetric]; exact G.orth₂_init)

/-- Ambient velocity orthogonality and unit speed along `S.horizonEmb ∘ G.γ`. -/
theorem ambient_props (t : ℝ) :
    let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ G.γ) t (1 : ℝ)
    S.g.form (S.horizonEmb (G.γ t)) v (S.Φ₁ (S.horizonEmb (G.γ t))) = 0 ∧
    S.g.form (S.horizonEmb (G.γ t)) v (S.Φ₂ (S.horizonEmb (G.γ t))) = 0 ∧
    S.g.form (S.horizonEmb (G.γ t)) v v = 1 := by
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ G.γ) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (G.γ t) (G.vel t) :=
    mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5)) t
      ((horizonEmb_contMDiff S).mdifferentiable (by simp) _)
      (G.γ_smooth.mdifferentiable (by simp) t) (1 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp, ← mfderiv_horizonEmb_ΦH₁]; exact G.orth₁ t
  · rw [hcomp, ← mfderiv_horizonEmb_ΦH₂]; exact G.orth₂ t
  · rw [hcomp]; exact G.unit_speed t

/-- Re-center `G` at time `t₀`. -/
def shift (t₀ : ℝ) : OrthHorizonGeodesic S where
  u₀ := tangentLift (E := Vec3) G.γ t₀
  unit_init := G.unit_speed t₀
  orth₁_init := G.orth₁ t₀
  orth₂_init := G.orth₂ t₀

theorem shift_γ (t₀ s : ℝ) : (G.shift t₀).γ s = G.γ (t₀ + s) :=
  maximalGeodesic_shift_H S G.u₀ t₀ s

/-- At any regular time `t₀`, `G.γ (t₀ + s) = R.sliceMap (σ * s)` for all `s : ℝ` with `σ = ±1`. -/
theorem eq_regularChart {t₀ : ℝ} (hreg : IsRegularH S (G.γ t₀)) (R : HorizonRegularChart S (G.γ t₀)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : ℝ, G.γ (t₀ + s) = R.sliceMap (σ * s) := by
  rcases horizon_regular_orth_unit_eq_pm hreg R (G.unit_speed t₀) (G.orth₁ t₀) (G.orth₂ t₀) with h | h
  · refine ⟨1, Or.inl rfl, fun s => ?_⟩
    rw [one_mul, R.sliceMap_eq, ← h]
    exact (exponential_along_geodesic_H S G.u₀ t₀ s).symm
  · refine ⟨-1, Or.inr rfl, fun s => ?_⟩
    rw [neg_one_mul, R.sliceMap_eq]
    have hsm : (-s) • R.e_n = s • G.vel t₀ := by rw [h, smul_neg, neg_smul]
    rw [hsm]
    exact (exponential_along_geodesic_H S G.u₀ t₀ s).symm

/-- At any pole time `t₀` with chart `P : HorizonPoleChart S (G.γ t₀) v`, `G.γ (t₀ + s) = P.sliceMap (s*a, s*b)`
globally, giving exact global `π`-reflection `axialH (v.1*π) (v.2*π) (G.γ (t₀ + s)) = G.γ (t₀ - s)`. -/
theorem eq_poleChart {t₀ : ℝ} {v : ℤ × ℤ} (P : HorizonPoleChart S (G.γ t₀) v) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      (∀ s : ℝ, G.γ (t₀ + s) = P.sliceMap (s * a, s * b)) ∧
      (∀ s : ℝ, axialH S ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (G.γ (t₀ + s)) = G.γ (t₀ - s)) := by
  obtain ⟨a, b, hab, hvel⟩ := horizon_pole_orth_unit_decomp P (G.unit_speed t₀) (G.orth₁ t₀) (G.orth₂ t₀)
  have hγ_eq : ∀ s : ℝ, G.γ (t₀ + s) = P.sliceMap (s * a, s * b) := fun s => by
    rw [P.sliceMap_eq]
    have hv : (s * a) • P.e₁ + (s * b) • P.e₂ = s • G.vel t₀ := by
      rw [hvel, smul_add, smul_smul, smul_smul]
    rw [hv]
    exact (exponential_along_geodesic_H S G.u₀ t₀ s).symm
  refine ⟨a, b, hab, hγ_eq, fun s => ?_⟩
  rw [hγ_eq s, P.sliceMap_equiv Real.pi (s * a, s * b), rotPlane_pi]
  have hneg : (-(s * a), -(s * b)) = ((-s) * a, (-s) * b) := by ext <;> ring
  rw [hneg, ← hγ_eq (-s), sub_eq_add_neg]

/-- Clopen surjectivity: `qH S ∘ G.γ : ℝ → BH S` hits every `U(1)²`-orbit in `S.H`! -/
theorem qH_surjective : Function.Surjective (fun t : ℝ => qH S (G.γ t)) := by
  let I : Set (BH S) := Set.range (fun t : ℝ => qH S (G.γ t))
  have hI_ne : I.Nonempty := ⟨qH S (G.γ 0), 0, rfl⟩
  have hI_open : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t₀, rfl⟩
    by_cases hreg : IsRegularH S (G.γ t₀)
    · obtain ⟨R⟩ := horizonRegularChart_exists S hreg
      obtain ⟨σ, hσ, hγ_eq⟩ := G.eq_regularChart hreg R
      let T_set : Set S.H := {q : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < R.δ ∧ axialH S θ₁ θ₂ (R.sliceMap r) = q}
      have hW_open : IsOpen (qH S '' T_set) := (horizonAction S).isOpenMap_proj _ R.tube_open
      have hW_mem : qH S (G.γ t₀) ∈ qH S '' T_set :=
        ⟨G.γ t₀, ⟨0, 0, 0, by simpa using R.δ_pos, by rw [R.sliceMap_zero, axialH_zero]⟩, rfl⟩
      have hW_sub : qH S '' T_set ⊆ I := by
        rintro _ ⟨_, ⟨θ₁, θ₂, r, _, rfl⟩, rfl⟩
        refine ⟨t₀ + σ * r, ?_⟩
        dsimp only
        rw [qH_axialH, hγ_eq (σ * r)]
        have hσ2 : σ * (σ * r) = r := by rcases hσ with rfl | rfl <;> ring
        rw [hσ2]
      exact mem_of_superset (hW_open.mem_nhds hW_mem) hW_sub
    · obtain ⟨v, ⟨P⟩⟩ := horizonPoleChart_exists S hreg
      obtain ⟨a, b, hab, hγ_eq, _⟩ := G.eq_poleChart P
      let T_set : Set S.H := {q : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
        w.1 ^ 2 + w.2 ^ 2 < P.δ ^ 2 ∧ axialH S θ₁ θ₂ (P.sliceMap w) = q}
      have hW_open : IsOpen (qH S '' T_set) := (horizonAction S).isOpenMap_proj _ P.tube_open
      have hW_mem : qH S (G.γ t₀) ∈ qH S '' T_set :=
        ⟨G.γ t₀, ⟨0, 0, (0, 0), by simp [sq_pos_of_pos P.δ_pos],
          by rw [P.sliceMap_zero, axialH_zero]⟩, rfl⟩
      have hW_sub : qH S '' T_set ⊆ I := by
        rintro _ ⟨_, ⟨θ₁, θ₂, w, _, rfl⟩, rfl⟩
        obtain ⟨θ, hθ⟩ := rotPlane_exists_of_unit hab w
        refine ⟨t₀ + Real.sqrt (w.1 ^ 2 + w.2 ^ 2), ?_⟩
        dsimp only
        rw [qH_axialH, hγ_eq]
        conv_rhs => rw [← hθ, ← P.sliceMap_equiv θ]
        rw [qH_axialH]
      exact mem_of_superset (hW_open.mem_nhds hW_mem) hW_sub
  have hI_closed : IsClosed I := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨q, rfl⟩ := (horizonAction S).proj_surj b
    by_cases hreg : IsRegularH S q
    · obtain ⟨R⟩ := horizonRegularChart_exists S hreg
      let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < R.δ ∧ axialH S θ₁ θ₂ (R.sliceMap r) = p}
      have hW_open : IsOpen (qH S '' T_set) := (horizonAction S).isOpenMap_proj _ R.tube_open
      have hW_mem : qH S q ∈ qH S '' T_set :=
        ⟨q, ⟨0, 0, 0, by simpa using R.δ_pos, by rw [R.sliceMap_zero, axialH_zero]⟩, rfl⟩
      refine mem_of_superset (hW_open.mem_nhds hW_mem) ?_
      rintro _ ⟨_, ⟨θ₁, θ₂, r, hr_lt, rfl⟩, rfl⟩ ⟨t₁, ht₁⟩
      apply hb
      rw [qH_axialH] at ht₁
      obtain ⟨α₁, α₂, hα⟩ := (qH_eq_iff S _ _).mp ht₁
      -- Construct orthogonal geodesic `η(s) = R.sliceMap (r + s)` passing through `R.sliceMap r`
      let G_R : OrthHorizonGeodesic S :=
        { u₀ := TotalSpace.mk' Vec3 q R.e_n
          unit_init := R.e_n_unit, orth₁_init := R.e_n_orth₁, orth₂_init := R.e_n_orth₂ }
      have hGR_eq : ∀ s : ℝ, G_R.γ s = R.sliceMap s := fun s => by
        rw [R.sliceMap_eq]
        exact (exponential_radial (DH S) (DH_smooth S) G_R.u₀
          (t := s) (by rw [geodesicComplete_H]; trivial)).2.symm
      have hreg_r : IsRegularH S (R.sliceMap r) := R.sliceMap_regular r hr_lt
      -- `v_rot = d(axialH α₁ α₂)(G.vel t₁)` is unit & orthogonal at `R.sliceMap r`, as is `G_R.vel r`
      obtain ⟨R_r⟩ := horizonRegularChart_exists S hreg_r
      have hv_unit : (gH S).form (R.sliceMap r)
          ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
          ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
        have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
            (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
              ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
                (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
          rintro _ rfl
          exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (G.vel t₁)).trans (G.unit_speed t₁)
        exact h1 hα
      have hv_o1 : (gH S).form (R.sliceMap r)
          ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
          (ΦH₁ S (R.sliceMap r)) = 0 := by
        have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
            (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₁ S p) = 0 := by
          rintro _ rfl
          rw [← mfderiv_axialH_ΦH₁ S α₁ α₂ (G.γ t₁)]
          exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₁ S (G.γ t₁))).trans (G.orth₁ t₁)
        exact h1 hα
      have hv_o2 : (gH S).form (R.sliceMap r)
          ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
          (ΦH₂ S (R.sliceMap r)) = 0 := by
        have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
            (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₂ S p) = 0 := by
          rintro _ rfl
          rw [← mfderiv_axialH_ΦH₂ S α₁ α₂ (G.γ t₁)]
          exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₂ S (G.γ t₁))).trans (G.orth₂ t₁)
        exact h1 hα
      have hGR_r_pm : (tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (G_R.vel r) = R_r.e_n ∨
          (tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (G_R.vel r) = -R_r.e_n := by
        have hcast : ∀ {p : S.H} (hp : G_R.γ r = p) (R' : HorizonRegularChart S p) (hreg' : IsRegularH S p),
            (tangentSpaceCast 𝓘(ℝ, Vec3) _ p) (G_R.vel r) = R'.e_n ∨
            (tangentSpaceCast 𝓘(ℝ, Vec3) _ p) (G_R.vel r) = -R'.e_n := by
          rintro _ rfl R' hreg'
          exact horizon_regular_orth_unit_eq_pm hreg' R' (G_R.unit_speed r) (G_R.orth₁ r) (G_R.orth₂ r)
        exact hcast (hGR_eq r) R_r hreg_r
      have hv_pm := horizon_regular_orth_unit_eq_pm hreg_r R_r hv_unit hv_o1 hv_o2
      -- Hence `axialH α₁ α₂ (G.γ (t₁ + s)) = G_R.γ (r + σ * s)` for some `σ ∈ {1, -1}`!
      have hex_σ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          tangentMap 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialHHomeo S α₁ α₂) (tangentLift (E := Vec3) G.γ t₁) =
          scaleVector σ (tangentLift (E := Vec3) G_R.γ r) := by
        have halign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            (tangentSpaceCast 𝓘(ℝ, Vec3) _ _)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)) =
            σ • (tangentSpaceCast 𝓘(ℝ, Vec3) _ (R.sliceMap r)) (G_R.vel r) := by
          rcases hv_pm with h1 | h1 <;> rcases hGR_r_pm with h2 | h2
          · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
          · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul, neg_neg]⟩
          · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul]⟩
          · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
        obtain ⟨σ, hσ, heq_v⟩ := halign
        refine ⟨σ, hσ, TotalSpace.ext (hα.trans (hGR_eq r).symm) ?_⟩
        change HEq (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)) (σ • G_R.vel r)
        have hhelp : ∀ {a b c : S.H} (hac : a = c) (hbc : b = c)
            (u : TangentSpace 𝓘(ℝ, Vec3) a) (v : TangentSpace 𝓘(ℝ, Vec3) b),
            (tangentSpaceCast 𝓘(ℝ, Vec3) a c) u = σ • (tangentSpaceCast 𝓘(ℝ, Vec3) b c) v →
            HEq u (σ • v) := by
          rintro a _ _ rfl rfl u v h; exact heq_of_eq h
        exact hhelp hα (hGR_eq r) _ _ heq_v
      obtain ⟨σ, hσ, htmap⟩ := hex_σ
      have hnat := (axialH_geodesic_naturality S α₁ α₂).2.1 (tangentLift (E := Vec3) G.γ t₁)
        (t := -σ * r) (by rw [geodesicComplete_H]; trivial)
      rw [htmap, maximalGeodesic_rescale (DH S) (DH_smooth S) σ _ (by rw [geodesicComplete_H]; trivial)] at hnat
      change maximalGeodesic (DH S) (DH_smooth S)
          (tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) G_R.u₀) r) (σ * (-σ * r)) =
        axialH S α₁ α₂ (maximalGeodesic (DH S) (DH_smooth S)
          (tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) G.u₀) t₁) (-σ * r)) at hnat
      rw [maximalGeodesic_shift_H, maximalGeodesic_shift_H] at hnat
      change G_R.γ (r + σ * (-σ * r)) = axialH S α₁ α₂ (G.γ (t₁ + -σ * r)) at hnat
      have hσ_r : r + σ * (-σ * r) = 0 := by rcases hσ with rfl | rfl <;> ring
      rw [hσ_r, hGR_eq 0, R.sliceMap_zero] at hnat
      exact ⟨t₁ + -σ * r, by dsimp only; rw [← qH_axialH S α₁ α₂, ← hnat]; rfl⟩
    · obtain ⟨v, ⟨P⟩⟩ := horizonPoleChart_exists S hreg
      let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
        w.1 ^ 2 + w.2 ^ 2 < P.δ ^ 2 ∧ axialH S θ₁ θ₂ (P.sliceMap w) = p}
      have hW_open : IsOpen (qH S '' T_set) := (horizonAction S).isOpenMap_proj _ P.tube_open
      have hW_mem : qH S q ∈ qH S '' T_set :=
        ⟨q, ⟨0, 0, (0, 0), by simp [sq_pos_of_pos P.δ_pos],
          by rw [P.sliceMap_zero, axialH_zero]⟩, rfl⟩
      refine mem_of_superset (hW_open.mem_nhds hW_mem) ?_
      rintro _ ⟨_, ⟨θ₁, θ₂, w, hw_lt, rfl⟩, rfl⟩ ⟨t₁, ht₁⟩
      apply hb
      rw [qH_axialH] at ht₁
      by_cases hw0 : w = (0, 0)
      · rw [hw0, P.sliceMap_zero] at ht₁; exact ⟨t₁, ht₁⟩
      · obtain ⟨α₁, α₂, hα⟩ := (qH_eq_iff S _ _).mp ht₁
        have hr_pos : 0 < Real.sqrt (w.1 ^ 2 + w.2 ^ 2) :=
          Real.sqrt_pos.mpr (by
            rcases not_and_or.mp (fun h : w.1 = 0 ∧ w.2 = 0 => hw0 (Prod.ext h.1 h.2)) with h1 | h2
            · linarith [sq_pos_of_ne_zero h1, sq_nonneg w.2]
            · linarith [sq_pos_of_ne_zero h2, sq_nonneg w.1])
        set r : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
        let a : ℝ := w.1 / r
        let b : ℝ := w.2 / r
        have hab : a ^ 2 + b ^ 2 = 1 := by
          dsimp only [a, b]; field_simp [hr_pos.ne']
          exact (Real.sq_sqrt (by positivity)).symm
        let e_w : TangentSpace 𝓘(ℝ, Vec3) q := a • P.e₁ + b • P.e₂
        have hew_unit : (gH S).form q e_w e_w = 1 := by
          simp only [e_w, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
            P.e₁_unit, P.e₂_unit, P.e₁₂_orth, (gH S).symmetric q P.e₂ P.e₁]; nlinarith
        have hew_o1 : (gH S).form q e_w (ΦH₁ S q) = 0 := by
          simp only [e_w, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
            P.e₁_orth₁, P.e₂_orth₁, mul_zero, add_zero]
        have hew_o2 : (gH S).form q e_w (ΦH₂ S q) = 0 := by
          simp only [e_w, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
            P.e₁_orth₂, P.e₂_orth₂, mul_zero, add_zero]
        let G_P : OrthHorizonGeodesic S :=
          { u₀ := TotalSpace.mk' Vec3 q e_w
            unit_init := hew_unit, orth₁_init := hew_o1, orth₂_init := hew_o2 }
        have hGP_eq : ∀ s : ℝ, G_P.γ s = P.sliceMap (s * a, s * b) := fun s => by
          rw [P.sliceMap_eq]
          have hv : (s * a) • P.e₁ + (s * b) • P.e₂ = s • e_w := by
            simp only [e_w, smul_add, smul_smul]
          rw [hv]
          exact (exponential_radial (DH S) (DH_smooth S) G_P.u₀
            (t := s) (by rw [geodesicComplete_H]; trivial)).2.symm
        have hGP_r : G_P.γ r = P.sliceMap w := by
          rw [hGP_eq r]; congr 1
          ext <;> simp [a, b, mul_div_cancel₀ _ hr_pos.ne']
        have hreg_w : IsRegularH S (P.sliceMap w) := (P.sliceMap_regular_iff w hw_lt).mpr hw0
        obtain ⟨R_w⟩ := horizonRegularChart_exists S hreg_w
        have hv_unit : (gH S).form (P.sliceMap w)
            ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
            ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
          have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
              (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
                (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
                ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
                  (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
            rintro _ rfl
            exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (G.vel t₁)).trans (G.unit_speed t₁)
          exact h1 hα
        have hv_o1 : (gH S).form (P.sliceMap w)
            ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
            (ΦH₁ S (P.sliceMap w)) = 0 := by
          have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
              (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
                (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₁ S p) = 0 := by
            rintro _ rfl
            rw [← mfderiv_axialH_ΦH₁ S α₁ α₂ (G.γ t₁)]
            exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₁ S (G.γ t₁))).trans (G.orth₁ t₁)
          exact h1 hα
        have hv_o2 : (gH S).form (P.sliceMap w)
            ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
            (ΦH₂ S (P.sliceMap w)) = 0 := by
          have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
              (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
                (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₂ S p) = 0 := by
            rintro _ rfl
            rw [← mfderiv_axialH_ΦH₂ S α₁ α₂ (G.γ t₁)]
            exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₂ S (G.γ t₁))).trans (G.orth₂ t₁)
          exact h1 hα
        have hGP_r_pm : (tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (G_P.vel r) = R_w.e_n ∨
            (tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (G_P.vel r) = -R_w.e_n := by
          have hcast : ∀ {p : S.H} (hp : G_P.γ r = p) (R' : HorizonRegularChart S p) (hreg' : IsRegularH S p),
              (tangentSpaceCast 𝓘(ℝ, Vec3) _ p) (G_P.vel r) = R'.e_n ∨
              (tangentSpaceCast 𝓘(ℝ, Vec3) _ p) (G_P.vel r) = -R'.e_n := by
            rintro _ rfl R' hreg'
            exact horizon_regular_orth_unit_eq_pm hreg' R' (G_P.unit_speed r) (G_P.orth₁ r) (G_P.orth₂ r)
          exact hcast hGP_r R_w hreg_w
        have hv_pm := horizon_regular_orth_unit_eq_pm hreg_w R_w hv_unit hv_o1 hv_o2
        have hex_σ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            tangentMap 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialHHomeo S α₁ α₂) (tangentLift (E := Vec3) G.γ t₁) =
            scaleVector σ (tangentLift (E := Vec3) G_P.γ r) := by
          have halign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
              (tangentSpaceCast 𝓘(ℝ, Vec3) _ _)
                (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)) =
              σ • (tangentSpaceCast 𝓘(ℝ, Vec3) _ (P.sliceMap w)) (G_P.vel r) := by
            rcases hv_pm with h1 | h1 <;> rcases hGP_r_pm with h2 | h2
            · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
            · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul, neg_neg]⟩
            · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul]⟩
            · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
          obtain ⟨σ, hσ, heq_v⟩ := halign
          refine ⟨σ, hσ, TotalSpace.ext (hα.trans hGP_r.symm) ?_⟩
          change HEq (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)) (σ • G_P.vel r)
          have hhelp : ∀ {a b c : S.H} (hac : a = c) (hbc : b = c)
              (u : TangentSpace 𝓘(ℝ, Vec3) a) (v : TangentSpace 𝓘(ℝ, Vec3) b),
              (tangentSpaceCast 𝓘(ℝ, Vec3) a c) u = σ • (tangentSpaceCast 𝓘(ℝ, Vec3) b c) v →
              HEq u (σ • v) := by
            rintro a _ _ rfl rfl u v h; exact heq_of_eq h
          exact hhelp hα hGP_r _ _ heq_v
        obtain ⟨σ, hσ, htmap⟩ := hex_σ
        have hnat := (axialH_geodesic_naturality S α₁ α₂).2.1 (tangentLift (E := Vec3) G.γ t₁)
          (t := -σ * r) (by rw [geodesicComplete_H]; trivial)
        rw [htmap, maximalGeodesic_rescale (DH S) (DH_smooth S) σ _ (by rw [geodesicComplete_H]; trivial)] at hnat
        change maximalGeodesic (DH S) (DH_smooth S)
            (tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) G_P.u₀) r) (σ * (-σ * r)) =
          axialH S α₁ α₂ (maximalGeodesic (DH S) (DH_smooth S)
            (tangentLift (E := Vec3) (maximalGeodesic (DH S) (DH_smooth S) G.u₀) t₁) (-σ * r)) at hnat
        rw [maximalGeodesic_shift_H, maximalGeodesic_shift_H] at hnat
        change G_P.γ (r + σ * (-σ * r)) = axialH S α₁ α₂ (G.γ (t₁ + -σ * r)) at hnat
        have hσ_r : r + σ * (-σ * r) = 0 := by rcases hσ with rfl | rfl <;> ring
        rw [hσ_r, hGP_eq 0] at hnat
        simp only [zero_mul, P.sliceMap_zero] at hnat
        exact ⟨t₁ + -σ * r, by dsimp only; rw [← qH_axialH S α₁ α₂, ← hnat]; rfl⟩
  have hI_univ : I = Set.univ := isClopen_iff.mp ⟨hI_closed, hI_open⟩ |>.resolve_left hI_ne.ne_empty
  intro b
  have hb : b ∈ I := by rw [hI_univ]; trivial
  exact hb

/-- If `qH (G.γ t₁) = qH (G.γ t₂)` where `G.γ t₂` is regular, then there exist `α₁, α₂` and
`σ ∈ {1, -1}` such that `axialH α₁ α₂ (G.γ (t₁ + s)) = G.γ (t₂ + σ * s)` for all `s : ℝ`. -/
theorem orbit_match_regular {t₁ t₂ : ℝ} (hreg₂ : IsRegularH S (G.γ t₂))
    (heq : qH S (G.γ t₁) = qH S (G.γ t₂)) :
    ∃ (α₁ α₂ σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ s : ℝ, axialH S α₁ α₂ (G.γ (t₁ + s)) = G.γ (t₂ + σ * s) := by
  obtain ⟨α₁, α₂, hα⟩ := (qH_eq_iff S _ _).mp heq
  obtain ⟨R₂⟩ := horizonRegularChart_exists S hreg₂
  have hv_unit : (gH S).form (G.γ t₂)
      ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
      ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
    have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
        (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
          ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) = 1 := by
      rintro _ rfl
      exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (G.vel t₁)).trans (G.unit_speed t₁)
    exact h1 hα
  have hv_o1 : (gH S).form (G.γ t₂)
      ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
      (ΦH₁ S (G.γ t₂)) = 0 := by
    have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
        (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₁ S p) = 0 := by
      rintro _ rfl
      rw [← mfderiv_axialH_ΦH₁ S α₁ α₂ (G.γ t₁)]
      exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₁ S (G.γ t₁))).trans (G.orth₁ t₁)
    exact h1 hα
  have hv_o2 : (gH S).form (G.γ t₂)
      ((tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)))
      (ΦH₂ S (G.γ t₂)) = 0 := by
    have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ t₁) = p),
        (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁))) (ΦH₂ S p) = 0 := by
      rintro _ rfl
      rw [← mfderiv_axialH_ΦH₂ S α₁ α₂ (G.γ t₁)]
      exact (axialH_isom S α₁ α₂ (G.γ t₁) (G.vel t₁) (ΦH₂ S (G.γ t₁))).trans (G.orth₂ t₁)
    exact h1 hα
  have h1 := horizon_regular_orth_unit_eq_pm hreg₂ R₂ hv_unit hv_o1 hv_o2
  have h2 := horizon_regular_orth_unit_eq_pm hreg₂ R₂ (G.unit_speed t₂) (G.orth₁ t₂) (G.orth₂ t₂)
  have hex_σ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (tangentSpaceCast 𝓘(ℝ, Vec3) _ _) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁)) =
      σ • G.vel t₂ := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul, neg_neg]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul]⟩
    · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
  obtain ⟨σ, hσ, hvel_c⟩ := hex_σ
  refine ⟨α₁, α₂, σ, hσ, fun s => ?_⟩
  have hvel : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ t₁) (G.vel t₁) =
      (tangentSpaceCast 𝓘(ℝ, Vec3) _ _).symm (σ • G.vel t₂) := by
    rw [← hvel_c]; exact (tangentSpaceCast 𝓘(ℝ, Vec3) _ _).symm_apply_apply _ |>.symm
  exact axialH_geodesic_eq_shift S G.u₀ hα hvel s

/-- A reflection `axialH α₁ α₂ (G.γ (t₁ + s)) = G.γ (t₂ - s)` cannot have a regular midpoint
`m = (t₁ + t₂) / 2`! -/
theorem no_regular_reflection {α₁ α₂ t₁ t₂ : ℝ}
    (hreg_m : IsRegularH S (G.γ ((t₁ + t₂) / 2)))
    (hrefl : ∀ s : ℝ, axialH S α₁ α₂ (G.γ (t₁ + s)) = G.γ (t₂ - s)) : False := by
  let m : ℝ := (t₁ + t₂) / 2
  have hfix : axialH S α₁ α₂ (G.γ m) = G.γ m := by
    have h := hrefl ((t₂ - t₁) / 2)
    have h1 : t₁ + (t₂ - t₁) / 2 = m := by dsimp only [m]; ring
    have h2 : t₂ - (t₂ - t₁) / 2 = m := by dsimp only [m]; ring
    rwa [h1, h2] at h
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := horizon_regular_stab_trivial S hreg_m hfix
  have hid : ∀ q : S.H, axialH S α₁ α₂ q = q := fun q => by
    rw [hk₁, hk₂]
    have h := periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S) k₁ k₂ 0 0 q
    simpa [axialH_zero] using h
  have hsym : ∀ r : ℝ, G.γ (m + r) = G.γ (m - r) := fun r => by
    have h := hrefl ((t₂ - t₁) / 2 + r)
    rw [hid] at h
    have h1 : t₁ + ((t₂ - t₁) / 2 + r) = m + r := by dsimp only [m]; ring
    have h2 : t₂ - ((t₂ - t₁) / 2 + r) = m - r := by dsimp only [m]; ring
    rwa [h1, h2] at h
  -- Differentiate `r ↦ G.γ (m + r) = G.γ (m - r)` at `r = 0`: `G.vel m = -G.vel m`!
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) G.γ m :=
    G.γ_smooth.mdifferentiable (by simp) m
  have h_eq_fun : (fun r : ℝ => G.γ (1 * r + m)) = (fun r : ℝ => G.γ ((-1) * r + m)) := by
    funext r
    have h1 : (1 : ℝ) * r + m = m + r := by ring
    have h2 : (-1 : ℝ) * r + m = m - r := by ring
    rw [h1, h2, hsym r]
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) G.γ (1 * (0 : ℝ) + m) := by simpa using hmd
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) G.γ ((-1) * (0 : ℝ) + m) := by simpa using hmd
  have hv1 := curveVelocity_affine_comp (a := 1) (b := m) (t := 0) hmd1
  have hv2 := curveVelocity_affine_comp (a := -1) (b := m) (t := 0) hmd2
  change curveVelocity (I := 𝓘(ℝ, Vec3)) (fun r : ℝ => G.γ (1 * r + m)) 0 = _ at hv1
  change curveVelocity (I := 𝓘(ℝ, Vec3)) (fun r : ℝ => G.γ ((-1) * r + m)) 0 = _ at hv2
  have hvel_neg : G.vel m = -G.vel m := by
    have hsame : curveVelocity (I := 𝓘(ℝ, Vec3)) (fun r : ℝ => G.γ (1 * r + m)) 0 =
        curveVelocity (I := 𝓘(ℝ, Vec3)) (fun r : ℝ => G.γ ((-1) * r + m)) 0 := by
      congr 1
    have hcast : ∀ {a b : S.H} (hab : a = b) (v : TangentSpace 𝓘(ℝ, Vec3) a)
        (w : TangentSpace 𝓘(ℝ, Vec3) b), HEq v w →
        (tangentSpaceCast 𝓘(ℝ, Vec3) a b) v = w := by rintro a _ rfl v w h; exact eq_of_heq h
    rw [hv1, hv2] at hsame
    have h01 : (1 : ℝ) * 0 + m = m := by ring
    have h02 : (-1 : ℝ) * 0 + m = m := by ring
    -- Evaluate at `0` using `h01`, `h02`
    have he1 : (1 : ℝ) • curveVelocity (I := 𝓘(ℝ, Vec3)) G.γ (1 * (0 : ℝ) + m) =
        (-1 : ℝ) • curveVelocity (I := 𝓘(ℝ, Vec3)) G.γ ((-1) * (0 : ℝ) + m) := hsame
    have h_inner : ∀ {r₁ r₂ : ℝ} (h1 : r₁ = m) (h2 : r₂ = m),
        HEq ((1 : ℝ) • G.vel r₁) ((-1 : ℝ) • G.vel r₂) → G.vel m = -G.vel m := by
      rintro _ _ rfl rfl h
      have h' := eq_of_heq h
      simpa using h'
    exact h_inner h01 h02 (heq_of_eq he1)
  have hv0 : G.vel m = 0 := by
    have h2 : (2 : ℝ) • G.vel m = 0 := by
      calc (2 : ℝ) • G.vel m = G.vel m + G.vel m := two_smul ℝ _
        _ = G.vel m + -G.vel m := by conv_rhs => rw [← hvel_neg]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 := G.unit_speed m
  rw [hv0, map_zero] at h1
  norm_num at h1

end OrthHorizonGeodesic

/-- Existence of at least one `OrthHorizonGeodesic S`. -/
theorem exists_orthHorizonGeodesic (S : SmoothVacuumBlackHoleExterior) :
    Nonempty (OrthHorizonGeodesic S) := by
  have ⟨q₀⟩ : Nonempty S.H := inferInstance
  by_cases hreg : IsRegularH S q₀
  · obtain ⟨R⟩ := horizonRegularChart_exists S hreg
    exact ⟨{ u₀ := TotalSpace.mk' Vec3 q₀ R.e_n
             unit_init := R.e_n_unit
             orth₁_init := R.e_n_orth₁
             orth₂_init := R.e_n_orth₂ }⟩
  · obtain ⟨_, ⟨P⟩⟩ := horizonPoleChart_exists S hreg
    exact ⟨{ u₀ := TotalSpace.mk' Vec3 q₀ P.e₁
             unit_init := P.e₁_unit
             orth₁_init := P.e₁_orth₁
             orth₂_init := P.e₁_orth₂ }⟩

/-- The regular locus `{q : S.H | IsRegularH S q}` is open in `S.H`. -/
theorem isOpen_isRegularH (S : SmoothVacuumBlackHoleExterior) :
    IsOpen {q : S.H | IsRegularH S q} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨R⟩ := horizonRegularChart_exists S hq
  let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < R.δ ∧ axialH S θ₁ θ₂ (R.sliceMap r) = p}
  refine mem_of_superset (R.tube_open.mem_nhds
    ⟨0, 0, 0, by simpa using R.δ_pos, by rw [R.sliceMap_zero, axialH_zero]⟩) ?_
  rintro _ ⟨θ₁, θ₂, r, hr, rfl⟩
  exact isRegularH_axialH S θ₁ θ₂ (R.sliceMap_regular r hr)

end HorizonGeodesics

/-! ## Section 2: Elimination of Pole-Free `S¹` Horizon Quotients -/

section EliminatePoleFreeHorizon

def horizonFst (S : SmoothVacuumBlackHoleExterior) (x : HorizonCylinder S.H) : ℝ := x.1

def horizonMk (S : SmoothVacuumBlackHoleExterior) (ρ : ℝ) (q : S.H) : HorizonCylinder S.H := (ρ, q)

theorem horizonCylinder_fst_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) ∞ (horizonFst S) := by
  rw [contMDiff_iff]
  refine ⟨continuous_fst, fun _ _ => contDiff_fst.contDiffOn⟩

theorem horizonCylinder_mk_contMDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SmoothVacuumBlackHoleExterior) {f : E → ℝ} {g : E → S.H}
    (hf : ContDiff ℝ ∞ f) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞ g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Vec3) ∞ (fun x : E => horizonMk S (f x) (g x)) := by
  rw [contMDiff_iff]
  refine ⟨hf.continuous.prodMk hg.continuous, fun x y => ?_⟩
  have hg_tr := (contMDiff_iff.mp hg).2 x y.2
  exact (hf.contDiffOn).prodMk (hg_tr.mono fun v ⟨hv1, hv2⟩ => ⟨hv1, ⟨hv2.1.2, trivial⟩⟩)

/-- Angular Gram determinant `det !![g(Φ₁, Φ₁), g(Φ₁, Φ₂); g(Φ₂, Φ₁), g(Φ₂, Φ₂)]` on `S.M`. -/
private def angGramDet (S : SmoothVacuumBlackHoleExterior) (p : S.M) : ℝ :=
  S.g.form p (S.Φ₁ p) (S.Φ₁ p) * S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
    (S.g.form p (S.Φ₁ p) (S.Φ₂ p)) ^ 2

private theorem continuous_angGramDet (S : SmoothVacuumBlackHoleExterior) :
    Continuous (angGramDet S) := by
  have h11 : Continuous (fun p : S.M => S.g.form p (S.Φ₁ p) (S.Φ₁ p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      continuousAt_metric_pair S continuousAt_id
        (Φ₁_smooth S).continuous.continuousAt (Φ₁_smooth S).continuous.continuousAt
  have h22 : Continuous (fun p : S.M => S.g.form p (S.Φ₂ p) (S.Φ₂ p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      continuousAt_metric_pair S continuousAt_id
        (Φ₂_smooth S).continuous.continuousAt (Φ₂_smooth S).continuous.continuousAt
  have h12 : Continuous (fun p : S.M => S.g.form p (S.Φ₁ p) (S.Φ₂ p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      continuousAt_metric_pair S continuousAt_id
        (Φ₁_smooth S).continuous.continuousAt (Φ₂_smooth S).continuous.continuousAt
  exact (h11.mul h22).sub (h12.pow 2)

private theorem angGramDet_pos_of_isRegularH (S : SmoothVacuumBlackHoleExterior) {q : S.H}
    (hreg : IsRegularH S q) : 0 < angGramDet S (S.horizonEmb q) := by
  let a := (gH S).form q (ΦH₁ S q) (ΦH₁ S q)
  let b := (gH S).form q (ΦH₁ S q) (ΦH₂ S q)
  let c := (gH S).form q (ΦH₂ S q) (ΦH₂ S q)
  have ha_eq : S.g.form (S.horizonEmb q) (S.Φ₁ (S.horizonEmb q)) (S.Φ₁ (S.horizonEmb q)) = a := by
    rw [← mfderiv_horizonEmb_ΦH₁]; rfl
  have hb_eq : S.g.form (S.horizonEmb q) (S.Φ₁ (S.horizonEmb q)) (S.Φ₂ (S.horizonEmb q)) = b := by
    rw [← mfderiv_horizonEmb_ΦH₁, ← mfderiv_horizonEmb_ΦH₂]; rfl
  have hc_eq : S.g.form (S.horizonEmb q) (S.Φ₂ (S.horizonEmb q)) (S.Φ₂ (S.horizonEmb q)) = c := by
    rw [← mfderiv_horizonEmb_ΦH₂]; rfl
  rw [angGramDet, ha_eq, hb_eq, hc_eq]
  have hΦ1_ne : ΦH₁ S q ≠ 0 := fun h0 => by
    have := congrFun (hreg ![1, 0] (by simp [h0])) 0; norm_num at this
  have ha_pos : 0 < a := gH_pos S q hΦ1_ne
  let w : TangentSpace 𝓘(ℝ, Vec3) q := a • ΦH₂ S q - b • ΦH₁ S q
  have hw_ne : w ≠ 0 := fun h0 => by
    have hcomb : (-b) • ΦH₁ S q + a • ΦH₂ S q = 0 := by
      dsimp only [w] at h0; rw [neg_smul]; abel_nf at h0 ⊢; exact h0
    have := congrFun (hreg ![-b, a] (by simpa using hcomb)) 1
    exact ha_pos.ne' (by simpa using this)
  have hw_pos : 0 < (gH S).form q w w := gH_pos S q hw_ne
  have hval : (gH S).form q w w = a * (a * c - b ^ 2) := by
    simp only [w, map_sub, map_smul, sub_apply, _root_.smul_apply, smul_eq_mul,
      (gH S).symmetric q (ΦH₂ S q) (ΦH₁ S q)]
    change a * (a * c - b * b) - b * (a * b - b * a) = a * (a * c - b ^ 2)
    ring
  rw [hval] at hw_pos
  nlinarith

private theorem linear_indep_of_angGramDet_pos (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hpos : 0 < angGramDet S p) :
    ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0 := by
  intro c hc
  have h1 : c 0 * S.g.form p (S.Φ₁ p) (S.Φ₁ p) + c 1 * S.g.form p (S.Φ₁ p) (S.Φ₂ p) = 0 := by
    have h := congrArg (fun v => S.g.form p (S.Φ₁ p) v) hc
    simpa [map_add, map_smul, smul_eq_mul] using h
  have h2 : c 0 * S.g.form p (S.Φ₁ p) (S.Φ₂ p) + c 1 * S.g.form p (S.Φ₂ p) (S.Φ₂ p) = 0 := by
    have h := congrArg (fun v => S.g.form p (S.Φ₂ p) v) hc
    rw [map_add, map_smul, map_smul, map_zero, S.g.symmetric p (S.Φ₂ p) (S.Φ₁ p)] at h
    simpa [smul_eq_mul] using h
  have hdet : angGramDet S p ≠ 0 := hpos.ne'
  have hc0 : c 0 = 0 := by
    have hm : c 0 * angGramDet S p = 0 := by
      dsimp only [angGramDet]
      calc c 0 * (S.g.form p (S.Φ₁ p) (S.Φ₁ p) * S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
            S.g.form p (S.Φ₁ p) (S.Φ₂ p) ^ 2)
          = (c 0 * S.g.form p (S.Φ₁ p) (S.Φ₁ p) + c 1 * S.g.form p (S.Φ₁ p) (S.Φ₂ p)) *
              S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
            (c 0 * S.g.form p (S.Φ₁ p) (S.Φ₂ p) + c 1 * S.g.form p (S.Φ₂ p) (S.Φ₂ p)) *
              S.g.form p (S.Φ₁ p) (S.Φ₂ p) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hm).resolve_right hdet
  have hc1 : c 1 = 0 := by
    have hm : c 1 * angGramDet S p = 0 := by
      dsimp only [angGramDet]
      calc c 1 * (S.g.form p (S.Φ₁ p) (S.Φ₁ p) * S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
            S.g.form p (S.Φ₁ p) (S.Φ₂ p) ^ 2)
          = (c 0 * S.g.form p (S.Φ₁ p) (S.Φ₂ p) + c 1 * S.g.form p (S.Φ₂ p) (S.Φ₂ p)) *
              S.g.form p (S.Φ₁ p) (S.Φ₁ p) -
            (c 0 * S.g.form p (S.Φ₁ p) (S.Φ₁ p) + c 1 * S.g.form p (S.Φ₁ p) (S.Φ₂ p)) *
              S.g.form p (S.Φ₁ p) (S.Φ₂ p) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hm).resolve_right hdet
  ext i; fin_cases i <;> assumption

/-- **Every horizon cross-section `S.H` has at least one pole (`¬ IsRegularH S q`):**
if every point of `S.H` were regular, `BH S ≃ S¹` and `S.sliceCollar` would embed a regular
`S¹`-boundary collar into `BAll S`, contradicting `no_s1_boundary_collar`. -/
theorem exists_horizon_pole (S : SmoothVacuumBlackHoleExterior) (G : OrthHorizonGeodesic S) :
    ∃ t : ℝ, ¬ IsRegularH S (G.γ t) := by
  by_contra hno_pole
  push Not at hno_pole
  -- Step 1: Compactness of `BH S` forces `qH S ∘ G.γ` to repeat, giving minimal period `T_per > 0`.
  have hnot_inj : ¬ Function.Injective (fun t : ℝ => qH S (G.γ t)) := by
    intro hinj
    have hcov : ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
        IsOpen (qH S '' (G.γ '' Set.Ioo (t - δ) (t + δ))) := fun t => by
      obtain ⟨R⟩ := horizonRegularChart_exists S (hno_pole t)
      obtain ⟨σ, hσ, hγ_eq⟩ := G.eq_regularChart (hno_pole t) R
      refine ⟨R.δ, R.δ_pos, ?_⟩
      let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < R.δ ∧ axialH S θ₁ θ₂ (R.sliceMap r) = p}
      have heq : qH S '' (G.γ '' Set.Ioo (t - R.δ) (t + R.δ)) = qH S '' T_set := by
        ext b; constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          have hr : |σ * (s - t)| < R.δ := by
            rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_lt]
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine ⟨G.γ s, ⟨0, 0, σ * (s - t), hr, ?_⟩, rfl⟩
          rw [axialH_zero, ← hγ_eq (s - t)]; congr 1; ring
        · rintro ⟨_, ⟨θ₁, θ₂, r, hr, rfl⟩, rfl⟩
          refine ⟨G.γ (t + σ * r), ⟨t + σ * r, ?_, rfl⟩, ?_⟩
          · have habs : |σ * r| < R.δ := by
              rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]; exact hr
            rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
          · rw [qH_axialH, hγ_eq (σ * r)]
            have hσ2 : σ * (σ * r) = r := by rcases hσ with rfl | rfl <;> ring
            rw [hσ2]
      rw [heq]; exact (horizonAction S).isOpenMap_proj _ R.tube_open
    choose δ hδ_pos hδ_open using hcov
    have hcover : (Set.univ : Set (BH S)) ⊆ ⋃ t : ℝ, qH S '' (G.γ '' Set.Ioo (t - δ t) (t + δ t)) := by
      intro b _
      obtain ⟨t, rfl⟩ := G.qH_surjective b
      exact Set.mem_iUnion.mpr ⟨t, G.γ t, ⟨t, ⟨by linarith [hδ_pos t], by linarith [hδ_pos t]⟩, rfl⟩, rfl⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hδ_open hcover
    let M : ℝ := F.sup' (by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h0 : qH S (G.γ 0) ∈ (Set.univ : Set (BH S)) := trivial
      have := hF h0; simp [hem] at this) (fun t => t + δ t)
    have hmem : qH S (G.γ (M + 1)) ∈ ⋃ t ∈ F, qH S '' (G.γ '' Set.Ioo (t - δ t) (t + δ t)) :=
      hF trivial
    rcases Set.mem_iUnion₂.mp hmem with ⟨t, htF, _, ⟨s, hs, rfl⟩, hqs⟩
    have heq_s : s = M + 1 := hinj hqs
    have hle : t + δ t ≤ M := Finset.le_sup' (fun u => u + δ u) htF
    linarith [hs.2]
  -- Extract a positive period `p₀ > 0`
  have hex_pos : ∃ p₀ : ℝ, 0 < p₀ ∧ qH S (G.γ p₀) = qH S (G.γ 0) := by
    have hpair : ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ qH S (G.γ t₁) = qH S (G.γ t₂) := by
      by_contra h; push Not at h; exact hnot_inj fun a b hab => by by_contra hne; exact h a b hne hab
    obtain ⟨t₁, t₂, hne, hq⟩ := hpair
    have hlt : ∃ a b : ℝ, a < b ∧ qH S (G.γ a) = qH S (G.γ b) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨t₁, t₂, h, hq⟩
      · exact ⟨t₂, t₁, h, hq.symm⟩
    obtain ⟨a, b, hab, hqab⟩ := hlt
    obtain ⟨α₁, α₂, σ, hσ, hshift⟩ := G.orbit_match_regular (hno_pole b) hqab
    rcases hσ with rfl | rfl
    · refine ⟨b - a, sub_pos.mpr hab, ?_⟩
      have h := hshift (-a)
      simp only [add_neg_cancel, one_mul] at h
      have hba : b + -a = b - a := by ring
      rw [hba] at h
      exact (qH_axialH S α₁ α₂ (G.γ 0)).symm.trans (congrArg (qH S) h) |>.symm
    · exact absurd (G.no_regular_reflection (hno_pole _) (fun s => by simpa [sub_eq_add_neg] using hshift s)) id
  -- Minimal positive period `T_per = sInf {p > 0 | qH (G.γ p) = qH (G.γ 0)}`
  let P_set : Set ℝ := {p : ℝ | 0 < p ∧ qH S (G.γ p) = qH S (G.γ 0)}
  obtain ⟨R₀⟩ := horizonRegularChart_exists S (hno_pole 0)
  obtain ⟨σ₀, hσ₀, hγ0_eq⟩ := G.eq_regularChart (hno_pole 0) R₀
  have hP_lb : ∀ p ∈ P_set, R₀.δ ≤ p := fun p ⟨hp_pos, hp_eq⟩ => by
    by_contra hlt
    push Not at hlt
    obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hp_eq
    have hp_eq' : G.γ p = R₀.sliceMap (σ₀ * p) := by simpa using hγ0_eq p
    have h0_eq' : G.γ 0 = R₀.sliceMap 0 := by simpa using hγ0_eq 0
    rw [hp_eq'] at hθ
    conv_rhs at hθ => rw [h0_eq']
    have habs : |σ₀ * p| < R₀.δ := by
      rw [abs_mul, show |σ₀| = 1 by rcases hσ₀ with rfl | rfl <;> norm_num, one_mul,
        abs_of_pos hp_pos]; exact hlt
    have h0 := ((R₀.tube_inj θ₁ θ₂ (σ₀ * p) 0 habs (by simpa using R₀.δ_pos)).mp hθ).1
    have hσ0_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
    exact hp_pos.ne' ((mul_eq_zero.mp h0).resolve_left hσ0_ne)
  let T_per : ℝ := sInf P_set
  have hT_ge : R₀.δ ≤ T_per := le_csInf hex_pos hP_lb
  have hT_pos : 0 < T_per := lt_of_lt_of_le R₀.δ_pos hT_ge
  have hT_mem : T_per ∈ P_set := by
    refine ⟨hT_pos, ?_⟩
    have hcl : IsClosed {p : ℝ | R₀.δ ≤ p ∧ qH S (G.γ p) = qH S (G.γ 0)} :=
      (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq ((horizonAction S).continuous_proj.comp G.γ_smooth.continuous) continuous_const)
    have hsub : P_set ⊆ {p : ℝ | R₀.δ ≤ p ∧ qH S (G.γ p) = qH S (G.γ 0)} :=
      fun p hp => ⟨hP_lb p hp, hp.2⟩
    have hT_cl : T_per ∈ closure P_set := csInf_mem_closure hex_pos ⟨R₀.δ, hP_lb⟩
    exact (hcl.closure_subset_iff.mpr hsub hT_cl).2
  -- Exact global translation invariance `qH (G.γ (t + T_per)) = qH (G.γ t)` and exact periodicity iff!
  have hT_per_all : ∀ t : ℝ, qH S (G.γ (t + T_per)) = qH S (G.γ t) := by
    obtain ⟨α₁, α₂, σ, hσ, hshift⟩ := G.orbit_match_regular (hno_pole T_per) hT_mem.2.symm
    rcases hσ with rfl | rfl
    · intro t
      have h := hshift t
      simp only [zero_add, one_mul] at h
      rw [add_comm t T_per, ← h, qH_axialH]
    · exact absurd (G.no_regular_reflection (t₁ := 0) (t₂ := T_per) (hno_pole _)
        (fun s => by simpa [sub_eq_add_neg] using hshift s)) id
  have hT_per_z : ∀ (k : ℤ) (t : ℝ), qH S (G.γ (t + (k : ℝ) * T_per)) = qH S (G.γ t) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (↑(↑n + 1 : ℤ) : ℝ) * T_per = (t + (n : ℝ) * T_per) + T_per := by push_cast; ring
      rw [h1, hT_per_all]; exact ih t
    | pred n ih =>
      intro t
      have h1 : (t + (↑(-(n : ℤ) - 1) : ℝ) * T_per) + T_per = t + (↑(-(n : ℤ)) : ℝ) * T_per := by
        push_cast; ring
      rw [← hT_per_all, h1]; exact ih t
  have hqH_eq_iff_int : ∀ t₁ t₂ : ℝ, qH S (G.γ t₁) = qH S (G.γ t₂) →
      ∃ k : ℤ, t₁ = t₂ + (k : ℝ) * T_per := by
    intro t₁ t₂ hq
    obtain ⟨α₁, α₂, σ, hσ, hshift⟩ := G.orbit_match_regular (hno_pole t₁) hq.symm
    rcases hσ with rfl | rfl
    · have h0 : qH S (G.γ (t₁ - t₂)) = qH S (G.γ 0) := by
        have h := hshift (-t₂)
        simp only [add_neg_cancel, one_mul] at h
        have hsub : t₁ + -t₂ = t₁ - t₂ := by ring
        rw [hsub] at h
        exact ((qH_axialH S α₁ α₂ (G.γ 0)).symm.trans (congrArg (qH S) h)).symm
      let k : ℤ := ⌊(t₁ - t₂) / T_per⌋
      let r : ℝ := (t₁ - t₂) - (k : ℝ) * T_per
      have hr_nn : 0 ≤ r := by
        have hle := Int.floor_le ((t₁ - t₂) / T_per)
        have hmul := mul_le_mul_of_nonneg_right hle hT_pos.le
        rw [div_mul_cancel₀ _ hT_pos.ne'] at hmul
        dsimp only [r, k]; linarith
      have hr_lt : r < T_per := by
        have hlt := Int.lt_floor_add_one ((t₁ - t₂) / T_per)
        have hmul := mul_lt_mul_of_pos_right hlt hT_pos
        rw [div_mul_cancel₀ _ hT_pos.ne'] at hmul
        dsimp only [r, k]; linarith
      have hr_eq : qH S (G.γ r) = qH S (G.γ 0) := by
        have h1 : r + (k : ℝ) * T_per = t₁ - t₂ := by dsimp only [r]; ring
        rw [← hT_per_z k r, h1, h0]
      have hr0 : r = 0 := by
        rcases hr_nn.eq_or_lt with h | hpos
        · exact h.symm
        · have hge : T_per ≤ r := csInf_le ⟨R₀.δ, hP_lb⟩ ⟨hpos, hr_eq⟩
          linarith
      exact ⟨k, by dsimp only [r] at hr0; linarith⟩
    · exact absurd (G.no_regular_reflection (hno_pole _) (fun s => by simpa [sub_eq_add_neg] using hshift s)) id
  -- Step 2: Choose `c_ρ > 0` so `sliceCollar` on `[0, c_ρ] × S.H` lies in `U_col` and has `angGramDet > 0`.
  obtain ⟨U_col, hU_col_open, hU_col_sub, hU_col_range⟩ := S.sliceCollar_nhds
  let V_good : Set S.M := U_col ∩ {p : S.M | 0 < angGramDet S p}
  have hV_good_open : IsOpen V_good :=
    hU_col_open.inter (isOpen_lt continuous_const (continuous_angGramDet S))
  have hV_good_H : ∀ q : S.H, S.sliceCollar.map (0, q) ∈ V_good := fun q => by
    rw [S.sliceCollar_zero q]
    refine ⟨hU_col_sub ⟨q, rfl⟩, angGramDet_pos_of_isRegularH S ?_⟩
    obtain ⟨t, ht⟩ := G.qH_surjective (qH S q)
    obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp ht
    rw [← hθ]; exact isRegularH_axialH S θ₁ θ₂ (hno_pole t)
  have hpre_open : IsOpen (S.sliceCollar.map ⁻¹' V_good) :=
    hV_good_open.preimage S.sliceCollar.embedded.contMDiff.continuous
  have hslice_sub : ({(0 : ℝ)} ×ˢ (Set.univ : Set S.H)) ⊆ S.sliceCollar.map ⁻¹' V_good := by
    rintro ⟨r, q⟩ ⟨hr, _⟩
    have hr0 : r = 0 := Set.mem_singleton_iff.mp hr
    subst hr0
    exact hV_good_H q
  obtain ⟨W_r, W_H, hWr_o, _, h0Wr, hH_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hpre_open hslice_sub
  obtain ⟨c_ρ, hcρ_pos, hcρ_ball⟩ := Metric.isOpen_iff.mp hWr_o 0 (h0Wr rfl)
  let c₀ : ℝ := c_ρ / 2
  have hc0_pos : 0 < c₀ := half_pos hcρ_pos
  have hc0_good : ∀ (ρ : ℝ) (q : S.H), 0 ≤ ρ → ρ ≤ c₀ → S.sliceCollar.map (ρ, q) ∈ V_good := by
    intro ρ q h0 hle
    have hρ_mem : ρ ∈ W_r := hcρ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h0]
      dsimp only [c₀] at hle; linarith)
    exact hprod_sub ⟨hρ_mem, hH_sub trivial⟩
  -- Step 3: Build the `S¹`-boundary collar `H : unitInterval × ℝ → BAll S` and invoke `no_s1_boundary_collar`!
  let H : unitInterval × ℝ → BAll S := fun p =>
    qAll S ⟨S.sliceCollar.map (c₀ * (p.1 : ℝ), G.γ (T_per * p.2)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (mul_nonneg hc0_pos.le p.1.2.1)⟩
  have hH_cont : Continuous H := by
    have hpair : Continuous (fun p : unitInterval × ℝ =>
        ((c₀ * (p.1 : ℝ), G.γ (T_per * p.2)) : HorizonCylinder S.H)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (G.γ_smooth.continuous.comp (continuous_const.mul continuous_snd))
    exact (sliceAllAction S).continuous_proj.comp
      ((S.sliceCollar.embedded.contMDiff.continuous.comp hpair).subtype_mk _)
  have hH_per : ∀ (ρ : unitInterval) (t : ℝ), H (ρ, t + 1) = H (ρ, t) := fun ρ t => by
    have h1 : T_per * (t + 1) = T_per * t + T_per := by ring
    have hq_eq : qH S (G.γ (T_per * (t + 1))) = qH S (G.γ (T_per * t)) := by
      rw [h1, hT_per_all]
    obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hq_eq
    apply ((sliceAllAction S).proj_eq_iff _ _).mpr
    refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
    change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * (t + 1)))) =
      S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t))
    exact S.sliceCollar_axial θ₁ θ₂ (c₀ * (ρ : ℝ)) _ _ (by rw [← horizonEmb_axialH, hθ])
  have hH_bdy : ∀ t : ℝ, H (0, t) ∉ inclIntToAll S '' BRegSet S := fun t hmem => by
    rcases hmem with ⟨x, _, hx⟩
    have hnot : H (0, t) ∈ (Set.range (inclIntToAll S))ᶜ := by
      rw [range_inclIntToAll_compl]
      refine ⟨⟨S.horizonEmb (G.γ (T_per * t)),
        by rw [← S.sliceCollar_zero]; exact (S.sliceCollar_mem_slice_iff 0 _).mpr le_rfl⟩,
        ⟨G.γ (T_per * t), rfl⟩, ?_⟩
      apply congrArg (qAll S); apply Subtype.ext
      change S.horizonEmb (G.γ (T_per * t)) = S.sliceCollar.map (c₀ * 0, G.γ (T_per * t))
      rw [mul_zero, S.sliceCollar_zero]
    exact hnot ⟨x, hx⟩
  have hH_reg_ext : ∀ (ρ : ℝ) (q : S.H), 0 < ρ → ρ ≤ c₀ →
      S.sliceCollar.map (ρ, q) ∈ regularExterior S := fun ρ q hpos hle =>
    ⟨S.sliceCollar_pos_mem_exterior ρ q hpos,
     linear_indep_of_angGramDet_pos S (hc0_good ρ q hpos.le hle).2⟩
  have hH_int : ∀ (ρ : unitInterval), 0 < (ρ : ℝ) → ∀ t : ℝ,
      H (ρ, t) ∈ inclIntToAll S '' BRegSet S := fun ρ hρ t => by
    have hreg : S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t)) ∈ regularExterior S :=
      hH_reg_ext _ _ (mul_pos hc0_pos hρ) (by nlinarith [ρ.2.2])
    let q_i : S.SliceInt := sliceProj S (S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t)))
    have hqi_eq : S.sliceMarking.map q_i = S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t)) := by
      have hmem : S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t)) ∈
          S.slice ∩ exteriorOf S.timeOrient S.endChart S.R_end :=
        ⟨(S.sliceCollar_mem_slice_iff _ _).mpr (mul_nonneg hc0_pos.le ρ.2.1), hreg.1⟩
      rw [← S.sliceMarking_range] at hmem
      rcases hmem with ⟨q', hq'⟩
      dsimp only [q_i]; rw [← hq', sliceProj_sliceMarking]
    refine ⟨qInt S q_i, ⟨q_i, ?_, rfl⟩, ?_⟩
    · change S.sliceMarking.map q_i ∈ regularExterior S; rwa [hqi_eq]
    · rw [inclIntToAll_qInt]; apply congrArg (qAll S); exact Subtype.ext hqi_eq
  have hH_inj : ∀ (ρ₁ ρ₂ : unitInterval) (t₁ t₂ : ℝ),
      H (ρ₁, t₁) = H (ρ₂, t₂) → ρ₁ = ρ₂ ∧ ∃ k : ℤ, t₁ = t₂ + k := by
    intro ρ₁ ρ₂ t₁ t₂ heq
    obtain ⟨θ₁, θ₂, hθ⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
    have hθ_val : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (c₀ * (ρ₁ : ℝ), G.γ (T_per * t₁))) =
        S.sliceCollar.map (c₀ * (ρ₂ : ℝ), G.γ (T_per * t₂)) := congrArg Subtype.val hθ
    rw [S.sliceCollar_axial θ₁ θ₂ _ _ (axialH S θ₁ θ₂ (G.γ (T_per * t₁)))
      (horizonEmb_axialH S θ₁ θ₂ _).symm] at hθ_val
    have hinj_col := S.sliceCollar.embedded.isEmbedding.injective hθ_val
    have hρ_eq : ρ₁ = ρ₂ := Subtype.ext (mul_left_cancel₀ hc0_pos.ne' (congrArg Prod.fst hinj_col))
    have hq_eq : qH S (G.γ (T_per * t₁)) = qH S (G.γ (T_per * t₂)) := by
      have h2 : axialH S θ₁ θ₂ (G.γ (T_per * t₁)) = G.γ (T_per * t₂) := congrArg Prod.snd hinj_col
      rw [← h2, qH_axialH]
    obtain ⟨k, hk⟩ := hqH_eq_iff_int (T_per * t₁) (T_per * t₂) hq_eq
    refine ⟨hρ_eq, k, ?_⟩
    have hmul : T_per * t₁ = T_per * (t₂ + k) := by rw [hk]; ring
    exact mul_left_cancel₀ hT_pos.ne' hmul
  have hH_open : IsOpen (H '' {p : unitInterval × ℝ | (p.1 : ℝ) < 1}) := by
    -- Show the image equals `qAll S '' (Subtype.val ⁻¹' (U_col ∩ W_M))` where `W_M` cuts out `ρ < c₀`
    have hV_o : IsOpen ({x : HorizonCylinder S.H | x.1 < c₀}) :=
      isOpen_lt continuous_fst continuous_const
    obtain ⟨W_M, hWM_o, hWM_pre⟩ := S.sliceCollar.embedded.isEmbedding.isOpen_iff.mp hV_o
    let O_slice : Set S.slice := Subtype.val ⁻¹' (U_col ∩ W_M)
    have hOs_o : IsOpen O_slice := (hU_col_open.inter hWM_o).preimage continuous_subtype_val
    have heq_img : H '' {p : unitInterval × ℝ | (p.1 : ℝ) < 1} = qAll S '' O_slice := by
      ext b; constructor
      · rintro ⟨⟨ρ, t⟩, hρ_lt, rfl⟩
        refine ⟨⟨S.sliceCollar.map (c₀ * (ρ : ℝ), G.γ (T_per * t)),
          (S.sliceCollar_mem_slice_iff _ _).mpr (mul_nonneg hc0_pos.le ρ.2.1)⟩, ?_, rfl⟩
        refine ⟨(hc0_good _ _ (mul_nonneg hc0_pos.le ρ.2.1) (by nlinarith [ρ.2.2])).1, ?_⟩
        change (c₀ * (ρ : ℝ), G.γ (T_per * t)) ∈ S.sliceCollar.map ⁻¹' W_M
        rw [hWM_pre]; change c₀ * (ρ : ℝ) < c₀
        have hρ_lt' : (ρ : ℝ) < 1 := hρ_lt
        nlinarith [hc0_pos]
      · rintro ⟨⟨p, hp_sl⟩, ⟨hpU, hpW⟩, rfl⟩
        obtain ⟨⟨r, q⟩, hrq⟩ := hU_col_range ⟨hpU, hp_sl⟩
        change S.sliceCollar.map (r, q) = p at hrq
        have hr_nn : 0 ≤ r := (S.sliceCollar_mem_slice_iff r q).mp (hrq ▸ hp_sl)
        have hr_lt : r < c₀ := by
          have : (r, q) ∈ S.sliceCollar.map ⁻¹' W_M := by change S.sliceCollar.map (r, q) ∈ W_M; rwa [hrq]
          rwa [hWM_pre] at this
        obtain ⟨t, ht⟩ := G.qH_surjective (qH S q)
        obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp ht
        let ρ : unitInterval := ⟨r / c₀, ⟨div_nonneg hr_nn hc0_pos.le,
          (div_le_one hc0_pos).mpr hr_lt.le⟩⟩
        refine ⟨(ρ, t / T_per), (div_lt_one hc0_pos).mpr hr_lt, ?_⟩
        apply ((sliceAllAction S).proj_eq_iff _ _).mpr
        refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
        change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (c₀ * (r / c₀), G.γ (T_per * (t / T_per)))) = p
        rw [mul_div_cancel₀ _ hc0_pos.ne', mul_div_cancel₀ _ hT_pos.ne', ← hrq]
        exact S.sliceCollar_axial θ₁ θ₂ r _ _ (by rw [← horizonEmb_axialH, hθ])
    rw [heq_img]; exact (sliceAllAction S).isOpenMap_proj _ hOs_o
  -- Step 4: Local chart matching at `(1/2, 0)` into a `RegularSliceChart S q₀`.
  let p₀ : S.M := S.sliceCollar.map (c₀ / 2, G.γ 0)
  have hp0_reg : p₀ ∈ regularExterior S :=
    hH_reg_ext (c₀ / 2) (G.γ 0) (half_pos hc0_pos) (by linarith)
  let q₀ : S.SliceInt := sliceProj S p₀
  have hq0_eq : S.sliceMarking.map q₀ = p₀ := by
    have hmem : p₀ ∈ S.slice ∩ exteriorOf S.timeOrient S.endChart S.R_end :=
      ⟨(S.sliceCollar_mem_slice_iff _ _).mpr (half_pos hc0_pos).le, hp0_reg.1⟩
    rw [← S.sliceMarking_range] at hmem
    rcases hmem with ⟨q', hq'⟩
    dsimp only [q₀]; rw [← hq', sliceProj_sliceMarking]
  have hq0_reg : q₀ ∈ sliceIntReg S := by change S.sliceMarking.map q₀ ∈ regularExterior S; rwa [hq0_eq]
  obtain ⟨C₀⟩ := regularSliceChart_exists S hq0_reg
  have hm1 : C₀.m = 1 := regularSliceChart_m_eq_one C₀
  have hH_center : H (⟨1 / 2, by norm_num⟩, 0) = inclIntToAll S (qInt S q₀) := by
    rw [inclIntToAll_qInt]; apply congrArg (qAll S); apply Subtype.ext
    change S.sliceCollar.map (c₀ * (1 / 2), G.γ (T_per * 0)) = S.sliceMarking.map q₀
    rw [hq0_eq]; dsimp only [p₀]; rw [mul_zero]; congr 1; exact Prod.ext (by ring) rfl
  -- Smooth lift `ψ : Plane → S.SliceInt` near `(0, 0)` and local diffeomorphism comparison
  let ψ : Plane → S.SliceInt := fun w =>
    sliceProj S (S.sliceCollar.map (c₀ * (1 / 2 + w.1), G.γ (T_per * w.2)))
  have hψ0 : ψ (0, 0) = q₀ := by
    dsimp only [ψ, q₀, p₀]; congr 1; congr 1; exact Prod.ext (by ring) (by simp)
  have hψ_eq : ∀ w : Plane, 0 < 1 / 2 + w.1 →
      S.sliceMarking.map (ψ w) = S.sliceCollar.map (c₀ * (1 / 2 + w.1), G.γ (T_per * w.2)) := by
    intro w hw
    have hmem : S.sliceCollar.map (c₀ * (1 / 2 + w.1), G.γ (T_per * w.2)) ∈
        S.slice ∩ exteriorOf S.timeOrient S.endChart S.R_end :=
      ⟨(S.sliceCollar_mem_slice_iff _ _).mpr (mul_nonneg hc0_pos.le hw.le),
       S.sliceCollar_pos_mem_exterior _ _ (mul_pos hc0_pos hw)⟩
    rw [← S.sliceMarking_range] at hmem
    rcases hmem with ⟨q', hq'⟩
    dsimp only [ψ]; rw [← hq', sliceProj_sliceMarking]
  let f : Plane → Plane := fun w => (C₀.freeChart hm1) (qInt S (ψ w))
  have hf0 : f (0, 0) = (0, 0) := by dsimp only [f]; rw [hψ0, C₀.freeChart_center hm1]
  -- Compare `G4(x) = axialSlice (x 0) (x 1) (ψ (x 2, x 3))` with `F4(x) = axialSlice (x 0) (x 1) (C₀.sliceMap (x 2, x 3))`
  let G4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (ψ (x 2, x 3))
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C₀.sliceMap (x 2, x 3))
  have hG4_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ G4 0 := by
    have hcyl_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun x : Coord4 => horizonMk S (c₀ * (1 / 2 + x 2)) (G.γ (T_per * x 3))) :=
      horizonCylinder_mk_contMDiff S
        (contDiff_const.mul (contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2)))
        (G.γ_smooth.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff)
    have hcol_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ∞
        (fun x : Coord4 => S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + x 2)) (G.γ (T_per * x 3)))) :=
      S.sliceCollar.embedded.contMDiff.comp hcyl_sm
    have hψ_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (fun x : Coord4 => ψ (x 2, x 3)) 0 := by
      have h0_ext : S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + (0 : Coord4) 2)) (G.γ (T_per * (0 : Coord4) 3))) ∈
          S.exterior := S.sliceCollar_pos_mem_exterior _ _ (by simp; linarith)
      change ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (sliceProj S ∘ fun x : Coord4 =>
          S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + x 2)) (G.γ (T_per * x 3)))) 0
      exact ((sliceProj_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds h0_ext)).comp 0
        hcol_sm.contMDiffAt
    have h01 : ContMDiffAt 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) 0 :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff).contMDiffAt
    exact ((axialSlice_smooth S).contMDiffAt).comp 0 (h01.prodMk hψ_sm)
  have hG4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) G4 0) := by
    let Φ_cyl : Coord4 → HorizonCylinder S.H := fun x =>
      horizonMk S (c₀ * (1 / 2 + x 2)) (axialH S (x 0) (x 1) (G.γ (T_per * x 3)))
    have hΦ_eq : S.sliceMarking.map ∘ G4 =ᶠ[𝓝 (0 : Coord4)] S.sliceCollar.map ∘ Φ_cyl := by
      have ho : IsOpen {x : Coord4 | 0 < 1 / 2 + x 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_apply 2))
      filter_upwards [ho.mem_nhds (by change (0 : ℝ) < 1 / 2 + 0; norm_num)] with x hx
      change S.sliceMarking.map (axialSlice S (x 0) (x 1) (ψ (x 2, x 3))) =
        S.sliceCollar.map (c₀ * (1 / 2 + x 2), axialH S (x 0) (x 1) (G.γ (T_per * x 3)))
      rw [sliceMarking_axialSlice, hψ_eq (x 2, x 3) hx]
      exact S.sliceCollar_axial (x 0) (x 1) _ _ _ (horizonEmb_axialH S (x 0) (x 1) _).symm
    have hΦ_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × Vec3) ∞ Φ_cyl :=
      horizonCylinder_mk_contMDiff S
        (contDiff_const.mul (contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2)))
        ((axialH_smooth S).comp
          ((((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.prodMk
            (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff)).prodMk
            (G.γ_smooth.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff)))
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) G4 0) := by
      intro u v huv
      have hsub : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) G4 0 (u - v) = 0 := by
        rw [map_sub, huv, sub_self]
      set d : Coord4 := u - v
      have hL : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ G4) 0 d = 0 := by
        rw [mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
          0 (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
          (hG4_sm.mdifferentiableAt (by simp)) d, hsub, map_zero]
      have hR0 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ Φ_cyl) 0 d = 0 := by
        have heq_m := congrArg (fun T => T d)
          (hΦ_eq.mfderiv_eq (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord5)))
        rw [hL] at heq_m
        exact (tangentSpaceCast 𝓘(ℝ, Coord5) _ _).injective (heq_m.symm.trans (map_zero _).symm)
      have hR : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ Φ_cyl) 0 d =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (Φ_cyl 0)
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × Vec3) Φ_cyl 0 d) :=
        mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
          0 (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _)
          (hΦ_sm.mdifferentiable (by simp) 0) d
      have hcomp_eq : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (Φ_cyl 0)
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × Vec3) Φ_cyl 0 d) = 0 := hR.symm.trans hR0
      -- `mfderiv S.sliceCollar.map` is injective by `spacelike`!
      have hΦ_d0 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × Vec3) Φ_cyl 0 d = 0 := by
        by_contra hne
        have hpos := S.sliceCollar.spacelike (Φ_cyl 0) _ hne
        change 0 < S.g.form _ (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (Φ_cyl 0) _)
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (Φ_cyl 0) _) at hpos
        rw [hcomp_eq, map_zero] at hpos
        linarith
      -- Compute the two components of `mfderiv Φ_cyl 0 d = 0`!
      have hf1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (fun x : Coord4 => c₀ * (1 / 2 + x 2)) 0 d =
          c₀ * d 2 := by
        have hfd : HasFDerivAt (fun x : Coord4 => c₀ * (1 / 2 + x 2))
            (c₀ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) 0 := by
          have h := ((hasFDerivAt_const (1 / 2 : ℝ) (0 : Coord4)).add
            (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).hasFDerivAt).const_mul c₀
          simpa [zero_add] using h
        rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
      have hfst : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (horizonFst S ∘ Φ_cyl) 0 d = 0 := by
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, ℝ)) 0
          ((horizonCylinder_fst_contMDiff S).mdifferentiable (by simp) _)
          (hΦ_sm.mdifferentiable (by simp) 0) d
        rw [h1, hΦ_d0, map_zero]
      have hd2 : d 2 = 0 := by
        change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (fun x : Coord4 => c₀ * (1 / 2 + x 2)) 0 d = 0 at hfst
        rw [hf1] at hfst
        exact (mul_eq_zero.mp hfst).resolve_left hc0_pos.ne'
      -- Second component: `d 0 • ΦH₁ (G.γ 0) + d 1 • ΦH₂ (G.γ 0) + (d 3 * T_per) • G.vel 0 = 0`
      have hsnd : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 d = 0 := by
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Vec3)) 0
          ((horizonCylinder_snd_contMDiff S).mdifferentiable (by simp) _)
          (hΦ_sm.mdifferentiable (by simp) 0) d
        rw [h1, hΦ_d0, map_zero]
      let d0 : ℝ := d 0; let d1 : ℝ := d 1; let d3 : ℝ := d 3
      let u0 : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) := Pi.single 0 1
      let u1 : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) := Pi.single 1 1
      let u3 : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) := Pi.single 3 1
      let dT : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) := d
      have hde : dT = d0 • u0 + d1 • u1 + d3 • u3 := by
        change d = d0 • (Pi.single 0 1 : Coord4) + d1 • (Pi.single 1 1 : Coord4) +
          d3 • (Pi.single 3 1 : Coord4)
        ext i; fin_cases i <;> simp [d0, d1, d3, hd2]
      have heval : ∀ (i : Fin 4) (cur : ℝ → S.H),
          (fun t : ℝ => (horizonSnd S ∘ Φ_cyl) (t • Pi.single i 1)) = cur →
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single i 1) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) cur 0 (1 : ℝ) := fun i cur hcur => by
        have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) ∞ (fun t : ℝ => t • Pi.single i (1 : ℝ)) :=
          (contDiff_id.smul contDiff_const).contMDiff
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Vec3)) 0
          (((horizonCylinder_snd_contMDiff S).comp hΦ_sm).mdifferentiable (by simp) _)
          (hlin.mdifferentiable (by simp) 0) (1 : ℝ)
        have hfd : HasFDerivAt (fun t : ℝ => t • Pi.single i (1 : ℝ))
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ))) 0 :=
          (hasFDerivAt_id 0).smul_const _
        have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun t : ℝ => t • Pi.single i (1 : ℝ)) 0 (1 : ℝ) =
            Pi.single i 1 := by
          rw [mfderiv_eq_fderiv, hfd.fderiv]; exact one_smul ℝ _
        rw [hv, zero_smul] at hc
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => (horizonSnd S ∘ Φ_cyl) (t • Pi.single i 1)) 0 1 = _ at hc
        rw [hcur] at hc; exact hc.symm
      have he0 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 0 1) = ΦH₁ S (G.γ 0) :=
        heval 0 (fun t => axialH S t 0 (G.γ 0)) (by
          funext t
          change axialH S ((t • Pi.single 0 (1 : ℝ) : Coord4) 0) ((t • Pi.single 0 (1 : ℝ) : Coord4) 1)
            (G.γ (T_per * (t • Pi.single 0 (1 : ℝ) : Coord4) 3)) = axialH S t 0 (G.γ 0)
          simp)
      have he1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 1 1) = ΦH₂ S (G.γ 0) :=
        heval 1 (fun t => axialH S 0 t (G.γ 0)) (by
          funext t
          change axialH S ((t • Pi.single 1 (1 : ℝ) : Coord4) 0) ((t • Pi.single 1 (1 : ℝ) : Coord4) 1)
            (G.γ (T_per * (t • Pi.single 1 (1 : ℝ) : Coord4) 3)) = axialH S 0 t (G.γ 0)
          simp)
      have he3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 3 1) = T_per • G.vel 0 := by
        rw [heval 3 (fun t => G.γ (T_per * t + 0)) (by
          funext t
          change axialH S ((t • Pi.single 3 (1 : ℝ) : Coord4) 0) ((t • Pi.single 3 (1 : ℝ) : Coord4) 1)
            (G.γ (T_per * (t • Pi.single 3 (1 : ℝ) : Coord4) 3)) = G.γ (T_per * t + 0)
          simp [axialH_zero])]
        have hmd := G.γ_smooth.mdifferentiable (by simp) (T_per * (0 : ℝ) + 0)
        have h1 := curveVelocity_affine_comp (a := T_per) (b := 0) (t := 0) hmd
        have h0 : T_per * (0 : ℝ) + 0 = 0 := by ring
        rw [h0] at h1
        exact h1
      let Ls := mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) (0 : Coord4)
      have hsnd' : Ls dT = 0 := hsnd
      rw [hde] at hsnd'
      have hsum : Ls (d0 • u0 + d1 • u1 + d3 • u3) =
          d0 • ΦH₁ S (G.γ 0) + d1 • ΦH₂ S (G.γ 0) + (d3 * T_per) • G.vel 0 := by
        rw [Ls.map_add, Ls.map_add, Ls.map_smul, Ls.map_smul, Ls.map_smul]
        change d0 • mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 0 1) +
            d1 • mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 1 1) +
            d3 • mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Vec3) (horizonSnd S ∘ Φ_cyl) 0 (Pi.single 3 1) = _
        rw [he0, he1, he3]
        change (d0 • ΦH₁ S (G.γ 0) + d1 • ΦH₂ S (G.γ 0) + d3 • (T_per • G.vel 0) :
            TangentSpace 𝓘(ℝ, Vec3) (G.γ 0)) =
          (d0 • ΦH₁ S (G.γ 0) + d1 • ΦH₂ S (G.γ 0) + (d3 * T_per) • G.vel 0 :
            TangentSpace 𝓘(ℝ, Vec3) (G.γ 0))
        rw [smul_smul]
      rw [hsum] at hsnd'
      have hsnd'' : (d0 • ΦH₁ S (G.γ 0) + d1 • ΦH₂ S (G.γ 0) + (d3 * T_per) • G.vel 0 :
          TangentSpace 𝓘(ℝ, Vec3) (G.γ 0)) = 0 := hsnd'
      have hd3 : d 3 = 0 := by
        have h := congrArg (fun z => (gH S).form (G.γ 0) (G.vel 0) z) hsnd''
        simp only [map_add, map_smul, map_zero, smul_eq_mul, G.orth₁ 0, G.orth₂ 0, G.unit_speed 0,
          mul_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_right hT_pos.ne'
      change d0 • ΦH₁ S (G.γ 0) + d1 • ΦH₂ S (G.γ 0) + (d 3 * T_per) • G.vel 0 = 0 at hsnd''
      rw [hd3, zero_mul, zero_smul, add_zero] at hsnd''
      have hd01 := hno_pole 0 ![d0, d1] hsnd''
      have hd0 : d 0 = 0 := congrFun hd01 0
      have hd1 : d 1 = 0 := congrFun hd01 1
      have hd_zero : d = 0 := by ext i; fin_cases i <;> assumption
      exact sub_eq_zero.mp hd_zero
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4)) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) (G4 0)) := rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  -- Use local inverse of `F4` at `0` to get `f` smooth with invertible derivative `L : Plane ≃L[ℝ] Plane`!
  have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    have h0_eq : (0 : Coord4) = ![0, 0, (0 : Plane).1, (0 : Plane).2] := by ext i; fin_cases i <;> rfl
    rw [h0_eq]
    exact C₀.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C₀.δ_pos])
  have hF4_dom_open : IsOpen {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2} :=
    isOpen_lt (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2)) continuous_const
  have hF4_dom_0 : (0 : Coord4) ∈ {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2} := by
    simp [sq_pos_of_pos C₀.δ_pos]
  have hF4_smOn : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2} := by
    have h01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun x : Coord4 => (x 0, x 1))
        {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2} :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff).contMDiffOn
    have h23 : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (fun x : Coord4 => C₀.sliceMap (x 2, x 3))
        {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2} :=
      C₀.sliceMap_smooth.comp
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff.contMDiffOn
        (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (h01.prodMk h23)
  have hF4_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 0 :=
    hF4_smOn.contMDiffAt (hF4_dom_open.mem_nhds hF4_dom_0)
  have hF4_0 : F4 0 = q₀ := by
    change axialSlice S 0 0 (C₀.sliceMap (0, 0)) = q₀
    rw [C₀.sliceMap_zero, axialSlice_zero]
  have hG4_0 : G4 0 = q₀ := by
    change axialSlice S 0 0 (ψ (0, 0)) = q₀
    rw [hψ0, axialSlice_zero]
  obtain ⟨ρ₀, V_loc, F4_inv, hρ₀_pos, _, hV_open, hq0V, _, _, hF4_left, hF4_right, _, hF4inv_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv (rfl : Module.finrank ℝ Coord4 = Module.finrank ℝ Coord4)
      hF4_dom_open hF4_dom_0 hF4_smOn hF4_bij
  rw [hF4_0] at hq0V
  let T : Coord4 → Coord4 := fun x => F4_inv (G4 x)
  have hT0 : T 0 = 0 := by
    dsimp only [T]; rw [hG4_0, ← hF4_0, hF4_left 0 (Metric.mem_ball_self hρ₀_pos)]
  have hT_sm : ContDiffAt ℝ ∞ T 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((hF4inv_sm.contMDiffAt (hV_open.mem_nhds (hG4_0 ▸ hq0V))).comp 0 hG4_sm)
  -- `T` is a local diffeomorphism at `0` whose last two coords equal `f(x 2, x 3)` near `0`!
  have hT_bij : Function.Bijective (fderiv ℝ T 0) := by
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) 0
      ((hF4inv_sm.contMDiffAt (hV_open.mem_nhds (hG4_0 ▸ hq0V))).mdifferentiableAt (by simp))
      (hG4_sm.mdifferentiableAt (by simp))
    have hinv_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_inv (G4 0)) := by
      have hid : F4_inv ∘ F4 =ᶠ[𝓝 (0 : Coord4)] id := by
        filter_upwards [Metric.ball_mem_nhds (0 : Coord4) hρ₀_pos] with x hx
        exact hF4_left x hx
      have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (x := (0 : Coord4))
        ((hF4inv_sm.contMDiffAt (hV_open.mem_nhds (hF4_0 ▸ hq0V))).mdifferentiableAt (by simp))
        (hF4_sm.mdifferentiableAt (by simp))
      rw [hid.mfderiv_eq, mfderiv_id] at hcomp2
      rw [hG4_0, ← hF4_0]
      have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_inv (F4 0)) := by
        intro y
        refine ⟨mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 y, ?_⟩
        have h := ContinuousLinearMap.ext_iff.mp hcomp2 y
        exact h.symm
      have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) (F4 0)) =
          Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) (F4_inv (F4 0))) := rfl
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
    have heq_fd : (fderiv ℝ T 0 : Coord4 → Coord4) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_inv (G4 0) ∘
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) G4 0 := by
      funext v
      have h1 := hcomp v
      rw [mfderiv_eq_fderiv] at h1
      exact h1
    rw [heq_fd]; exact hinv_bij.comp hG4_bij
  -- Relate `(T x 2, T x 3)` to `f (x 2, x 3)` near `0`:
  have hT_eq_f : ∀ᶠ x : Coord4 in 𝓝 (0 : Coord4), (T x 2, T x 3) = f (x 2, x 3) := by
    have hmem_V : ∀ᶠ x : Coord4 in 𝓝 (0 : Coord4), G4 x ∈ V_loc :=
      hG4_sm.continuousAt.eventually (hV_open.mem_nhds (hG4_0 ▸ hq0V))
    have hT_small : ∀ᶠ x : Coord4 in 𝓝 (0 : Coord4), (T x 2) ^ 2 + (T x 3) ^ 2 < C₀.δ ^ 2 := by
      have hc : ContinuousAt (fun x : Coord4 => (T x 2) ^ 2 + (T x 3) ^ 2) 0 :=
        (((continuous_apply 2).continuousAt.comp hT_sm.continuousAt).pow 2).add
          (((continuous_apply 3).continuousAt.comp hT_sm.continuousAt).pow 2)
      exact hc.eventually (Iio_mem_nhds (by simp [hT0, sq_pos_of_pos C₀.δ_pos]))
    filter_upwards [hmem_V, hT_small] with x hxV hxδ
    have hFx : F4 (T x) = G4 x := hF4_right (G4 x) hxV
    have hq_eq : qInt S (C₀.sliceMap (T x 2, T x 3)) = qInt S (ψ (x 2, x 3)) := by
      have h1 : qInt S (F4 (T x)) = qInt S (G4 x) := congrArg (qInt S) hFx
      change (sliceIntAction S).proj ((sliceIntAction S).act _ _ (C₀.sliceMap (T x 2, T x 3))) =
        (sliceIntAction S).proj ((sliceIntAction S).act _ _ (ψ (x 2, x 3))) at h1
      rwa [(sliceIntAction S).proj_act, (sliceIntAction S).proj_act] at h1
    dsimp only [f]
    rw [← hq_eq, ← C₀.freeChart_symm_eq hm1]
    exact ((C₀.freeChart hm1).right_inv (by exact hxδ)).symm
  -- Hence `f w = (T ![0, 0, w.1, w.2] 2, T ![0, 0, w.1, w.2] 3)` near `(0, 0)`!
  let emb : Plane →L[ℝ] Coord4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => ![0, 0, w.1, w.2]
        map_add' := fun a b => by ext i; fin_cases i <;> simp
        map_smul' := fun r a => by ext i; fin_cases i <;> simp }
  let pr : Coord4 →L[ℝ] Plane :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => (x 2, x 3)
        map_add' := fun a b => by ext <;> simp
        map_smul' := fun r a => by ext <;> simp }
  have hf_ev : f =ᶠ[𝓝 (0, 0)] (fun w : Plane => pr (T (emb w))) := by
    have hemb0 : emb (0, 0) = (0 : Coord4) := by ext i; fin_cases i <;> rfl
    have hcont : ContinuousAt emb (0, 0) := emb.continuous.continuousAt
    filter_upwards [hcont.eventually (hemb0 ▸ hT_eq_f)] with w hw
    exact hw.symm
  have hfd_raw : HasFDerivAt f (pr.comp ((fderiv ℝ T 0).comp emb)) (0, 0) := by
    have hemb0 : emb (0, 0) = (0 : Coord4) := map_zero emb
    have hT_fd : HasFDerivAt T (fderiv ℝ T 0) (emb (0, 0)) := by
      rw [hemb0]; exact (hT_sm.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : Plane => pr (T (emb w)))
        (pr.comp ((fderiv ℝ T 0).comp emb)) (0, 0) :=
      pr.hasFDerivAt.comp (0, 0) (hT_fd.comp (0, 0) emb.hasFDerivAt)
    exact h1.congr_of_eventuallyEq hf_ev
  -- Show `pr ∘ fderiv ℝ T 0 ∘ emb` is bijective (`T` kills `(x 0, x 1)` in its last two coords!)
  have hT_zero_01 : ∀ (a b : ℝ), pr (fderiv ℝ T 0 ![a, b, 0, 0]) = (0, 0) := fun a b => by
    have hconst : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), pr (T ![t * a, t * b, 0, 0]) = f (0, 0) := by
      have hcur : ContinuousAt (fun t : ℝ => (![t * a, t * b, 0, 0] : Coord4)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact continuousAt_id.mul continuousAt_const
        · exact continuousAt_id.mul continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const
      have h0 : (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
      filter_upwards [hcur.eventually (h0 ▸ hT_eq_f)] with t ht
      simpa [pr] using ht
    have hderiv0 : HasDerivAt (fun t : ℝ => pr (T ![t * a, t * b, 0, 0])) (0, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (f (0, 0))).congr_of_eventuallyEq hconst
    have hderiv1 : HasDerivAt (fun t : ℝ => pr (T ![t * a, t * b, 0, 0]))
        (pr (fderiv ℝ T 0 ![a, b, 0, 0])) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => (![t * a, t * b, 0, 0] : Coord4)) ![a, b, 0, 0] 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
        · simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
        · exact hasDerivAt_const 0 0
        · exact hasDerivAt_const 0 0
      have h0 : (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
      have hT0' : HasFDerivAt T (fderiv ℝ T 0) (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0]) := by
        rw [h0]; exact (hT_sm.differentiableAt (by simp)).hasFDerivAt
      have h1 := hT0'.comp_hasDerivAt 0 hlin
      exact pr.hasFDerivAt.comp_hasDerivAt 0 h1
    exact hderiv1.unique hderiv0
  let L_clm : Plane →L[ℝ] Plane := pr.comp ((fderiv ℝ T 0).comp emb)
  have hL_surj : Function.Surjective L_clm := fun z => by
    obtain ⟨v, hv⟩ := hT_bij.2 (emb z)
    refine ⟨(v 2, v 3), ?_⟩
    have hv_decomp : v = ![v 0, v 1, 0, 0] + emb (v 2, v 3) := by ext i; fin_cases i <;> simp [emb]
    have hpr_v : pr (fderiv ℝ T 0 v) = z := by rw [hv]; rfl
    rw [hv_decomp, map_add, map_add, hT_zero_01 (v 0) (v 1)] at hpr_v
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, zero_add] at hpr_v
    exact hpr_v
  have hL_bij : Function.Bijective L_clm :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hL_surj, hL_surj⟩
  let L : Plane ≃L[ℝ] Plane := (LinearEquiv.ofBijective L_clm.toLinearMap hL_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt f (L : Plane →L[ℝ] Plane) (0, 0) := hfd_raw
  have hf_eq : ∀ᶠ w : Plane in 𝓝 (0, 0),
      ∃ hρ : 1 / 2 + w.1 ∈ Set.Icc (0 : ℝ) 1,
        H (⟨1 / 2 + w.1, hρ⟩, w.2) = inclIntToAll S (qInt S (C₀.sliceMap (f w))) := by
    have hball_w : ∀ᶠ w : Plane in 𝓝 (0, 0), |w.1| < 1 / 4 :=
      (continuous_fst.abs.continuousAt).eventually (Iio_mem_nhds (by norm_num))
    have hin_src : ∀ᶠ w : Plane in 𝓝 (0, 0), qInt S (ψ w) ∈ (C₀.freeChart hm1).source := by
      have hψ_cont : ContinuousAt ψ (0, 0) := by
        have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ ψ (0, 0) := by
          have h0_ext : S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + (0 : Plane).1)) (G.γ (T_per * (0 : Plane).2))) ∈
              S.exterior := S.sliceCollar_pos_mem_exterior _ _ (by simp; linarith)
          have hcol : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞
              (fun w : Plane => S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + w.1)) (G.γ (T_per * w.2)))) :=
            S.sliceCollar.embedded.contMDiff.comp
              (horizonCylinder_mk_contMDiff S
                (contDiff_const.mul (contDiff_const.add contDiff_fst))
                (G.γ_smooth.comp (contDiff_const.mul contDiff_snd).contMDiff))
          change ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞
            (sliceProj S ∘ fun w : Plane =>
              S.sliceCollar.map (horizonMk S (c₀ * (1 / 2 + w.1)) (G.γ (T_per * w.2)))) (0, 0)
          exact ((sliceProj_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds h0_ext)).comp
            (0, 0) hcol.contMDiffAt
        exact h1.continuousAt
      exact ((sliceIntAction S).continuous_proj.continuousAt.comp hψ_cont).eventually
        ((C₀.freeChart hm1).open_source.mem_nhds (by
          change qInt S (ψ (0, 0)) ∈ (C₀.freeChart hm1).source
          rw [hψ0]; exact C₀.center_mem_quotTube))
    filter_upwards [hball_w, hin_src] with w hw hsrc
    have hρ : 1 / 2 + w.1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [abs_lt] at hw; exact ⟨by linarith, by linarith⟩
    refine ⟨hρ, ?_⟩
    have hw_pos : 0 < 1 / 2 + w.1 := by rw [abs_lt] at hw; linarith
    rw [← C₀.freeChart_symm_eq hm1, show (C₀.freeChart hm1).symm (f w) = qInt S (ψ w) from
      (C₀.freeChart hm1).left_inv hsrc, inclIntToAll_qInt]
    apply congrArg (qAll S); apply Subtype.ext
    exact (hψ_eq w hw_pos).symm
  exact no_s1_boundary_collar H hH_cont hH_per hH_bdy hH_int hH_inj hH_open C₀ hH_center L f hf0 hfd hf_eq

end EliminatePoleFreeHorizon

/-! ## Section 3: Existence of Smooth Horizon Meridian Data -/

section ExistsHorizonMeridian

/-- **Main existence theorem for `HorizonMeridianData`:**
constructs primitive polar isotropy vectors `(vL, vR)` and full smooth meridian data
`HorizonMeridianData S vL vR` on `S.H`. -/
theorem exists_horizonMeridianRaw (S : SmoothVacuumBlackHoleExterior) :
    ∃ (vL vR : ℤ × ℤ), PrimitiveLatticeVec vL ∧ PrimitiveLatticeVec vR ∧
      Nonempty (HorizonMeridianData S vL vR) := by
  obtain ⟨G₀⟩ := exists_orthHorizonGeodesic S
  obtain ⟨t_p, ht_p⟩ := exists_horizon_pole S G₀
  let G : OrthHorizonGeodesic S := G₀.shift t_p
  have hpole0 : ¬ IsRegularH S (G.γ 0) := by
    have : G.γ 0 = G₀.γ t_p := by simpa [G] using G₀.shift_γ t_p 0
    rwa [this]
  obtain ⟨vL, ⟨P_L⟩⟩ := horizonPoleChart_exists S hpole0
  obtain ⟨aL, bL, habL, hγL_eq, hγL_refl⟩ := G.eq_poleChart P_L
  -- Step 1: Show `PosPoles := {t > 0 | ¬ IsRegularH S (G.γ t)}` is nonempty (else `[0, ∞)` injects into compact `BH S`).
  let PosPoles : Set ℝ := {t : ℝ | 0 < t ∧ ¬ IsRegularH S (G.γ t)}
  have hPos_ne : PosPoles.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hreg_pos : ∀ t : ℝ, 0 < t → IsRegularH S (G.γ t) := fun t ht => by
      by_contra hnr
      have : t ∈ PosPoles := ⟨ht, hnr⟩
      rw [hem] at this; exact this
    -- `qH S ∘ G.γ` is injective on `[0, ∞)`!
    have hinj_nn : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → qH S (G.γ t₁) = qH S (G.γ t₂) → t₁ = t₂ := by
      intro t₁ t₂ h1 h2 hq
      by_contra hne
      have hlt : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ qH S (G.γ a) = qH S (G.γ b) := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨t₁, t₂, h1, h, hq⟩
        · exact ⟨t₂, t₁, h2, h, hq.symm⟩
      obtain ⟨a, b, ha0, hab, hqab⟩ := hlt
      have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
      rcases ha0.eq_or_lt with rfl | ha_pos
      · obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hqab
        exact hpole0 (by
          have := isRegularH_axialH S (-θ₁) (-θ₂) (hreg_pos b hb_pos)
          rwa [← hθ, ← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero] at this)
      · obtain ⟨α₁, α₂, σ, hσ, hshift⟩ := G.orbit_match_regular (hreg_pos b hb_pos) hqab
        rcases hσ with rfl | rfl
        · have h0 := hshift (-a)
          simp only [add_neg_cancel, one_mul] at h0
          have hba : 0 < b + -a := by linarith
          exact hpole0 (by
            have := isRegularH_axialH S (-α₁) (-α₂) (hreg_pos (b + -a) hba)
            rwa [← h0, ← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero] at this)
        · exact G.no_regular_reflection (hreg_pos ((a + b) / 2) (by linarith))
            (fun s => by simpa [sub_eq_add_neg] using hshift s)
    -- Open cover of compact `BH S` by bounded subsets of `[0, ∞)` contradicts `hinj_nn`!
    have hq_nn_surj : ∀ b : BH S, ∃ t : ℝ, 0 ≤ t ∧ qH S (G.γ t) = b := fun b => by
      obtain ⟨t, rfl⟩ := G.qH_surjective b
      rcases le_total 0 t with ht | ht
      · exact ⟨t, ht, rfl⟩
      · refine ⟨-t, neg_nonneg.mpr ht, ?_⟩
        have h := hγL_refl t
        simp only [zero_add, zero_sub] at h
        rw [← h, qH_axialH]
    have hcov : ∀ t : ℝ, 0 ≤ t → ∃ (U : Set (BH S)) (B : ℝ),
        IsOpen U ∧ qH S (G.γ t) ∈ U ∧ ∀ b ∈ U, ∃ r : ℝ, 0 ≤ r ∧ r < B ∧ qH S (G.γ r) = b := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht_pos
      · let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
          w.1 ^ 2 + w.2 ^ 2 < P_L.δ ^ 2 ∧ axialH S θ₁ θ₂ (P_L.sliceMap w) = p}
        refine ⟨qH S '' T_set, P_L.δ, (horizonAction S).isOpenMap_proj _ P_L.tube_open,
          ⟨G.γ 0, ⟨0, 0, (0, 0), by simp [sq_pos_of_pos P_L.δ_pos],
            by rw [P_L.sliceMap_zero, axialH_zero]⟩, rfl⟩, ?_⟩
        rintro _ ⟨_, ⟨θ₁, θ₂, w, hw_lt, rfl⟩, rfl⟩
        obtain ⟨θ, hθ⟩ := rotPlane_exists_of_unit habL w
        let r := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
        have hr_lt : r < P_L.δ := by
          have hsq : r ^ 2 < P_L.δ ^ 2 := by rwa [Real.sq_sqrt (by positivity)]
          nlinarith [Real.sqrt_nonneg (w.1 ^ 2 + w.2 ^ 2), P_L.δ_pos]
        refine ⟨r, Real.sqrt_nonneg _, hr_lt, ?_⟩
        rw [qH_axialH]
        have h1 := hγL_eq r; simp only [zero_add] at h1
        rw [h1, ← hθ, ← P_L.sliceMap_equiv θ, qH_axialH]
      · obtain ⟨R⟩ := horizonRegularChart_exists S (hreg_pos t ht_pos)
        obtain ⟨σ, hσ, hγ_eq⟩ := G.eq_regularChart (hreg_pos t ht_pos) R
        let T_set : Set S.H := {p : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < R.δ ∧ axialH S θ₁ θ₂ (R.sliceMap r) = p}
        refine ⟨qH S '' T_set, t + R.δ, (horizonAction S).isOpenMap_proj _ R.tube_open,
          ⟨G.γ t, ⟨0, 0, 0, by simpa using R.δ_pos, by rw [R.sliceMap_zero, axialH_zero]⟩, rfl⟩, ?_⟩
        rintro _ ⟨_, ⟨θ₁, θ₂, r, hr_lt, rfl⟩, rfl⟩
        let s : ℝ := t + σ * r
        have hs_abs : |s| < t + R.δ := by
          have hσr : |σ * r| < R.δ := by
            rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]; exact hr_lt
          rw [abs_lt] at hσr ⊢
          exact ⟨by linarith, by linarith⟩
        refine ⟨|s|, abs_nonneg s, hs_abs, ?_⟩
        have hqs : qH S (G.γ s) = qH S (R.sliceMap r) := by
          dsimp only [s]; rw [hγ_eq (σ * r)]
          have hσ2 : σ * (σ * r) = r := by rcases hσ with rfl | rfl <;> ring
          rw [hσ2]
        rw [qH_axialH, ← hqs]
        rcases le_total 0 s with hs | hs
        · rw [abs_of_nonneg hs]
        · rw [abs_of_nonpos hs]
          have h := hγL_refl s; simp only [zero_add, zero_sub] at h
          rw [← h, qH_axialH]
    choose U B hU_open hU_mem hU_bd using fun x : {t : ℝ // 0 ≤ t} => hcov x.1 x.2
    have hcover : (Set.univ : Set (BH S)) ⊆ ⋃ x : {t : ℝ // 0 ≤ t}, U x := by
      intro b _
      obtain ⟨t, ht, rfl⟩ := hq_nn_surj b
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hU_mem ⟨t, ht⟩⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
    have hF_ne : F.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have := hF (Set.mem_univ (qH S (G.γ 0)))
      simp [hem] at this
    let M : ℝ := max 0 (F.sup' hF_ne B)
    have hmem : qH S (G.γ (M + 1)) ∈ ⋃ x ∈ F, U x := hF trivial
    rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxF, hxU⟩
    obtain ⟨r, hr0, hrB, hr_eq⟩ := hU_bd x _ hxU
    have heq : r = M + 1 := hinj_nn r (M + 1) hr0 (by dsimp only [M]; linarith [le_max_left (0 : ℝ) (F.sup' hF_ne B)]) hr_eq
    have hBM : B x ≤ M := le_trans (Finset.le_sup' B hxF) (le_max_right 0 _)
    linarith
  -- Step 2: Minimal positive pole `L_H = sInf PosPoles > 0`, with pole chart `P_R` and stabilizer `vR`.
  have hPos_lb : ∀ t ∈ PosPoles, P_L.δ ≤ t := fun t ⟨ht_pos, hnr⟩ => by
    by_contra hlt; push Not at hlt
    apply hnr
    have h1 := hγL_eq t; simp only [zero_add] at h1
    rw [h1]
    have hsq : (t * aL) ^ 2 + (t * bL) ^ 2 < P_L.δ ^ 2 := by
      have : (t * aL) ^ 2 + (t * bL) ^ 2 = t ^ 2 := by nlinarith [habL]
      rw [this]; nlinarith [P_L.δ_pos]
    refine (P_L.sliceMap_regular_iff _ hsq).mpr fun h0 => ?_
    have hta : t * aL = 0 := congrArg Prod.fst h0
    have htb : t * bL = 0 := congrArg Prod.snd h0
    have ha0 : aL = 0 := (mul_eq_zero.mp hta).resolve_left ht_pos.ne'
    have hb0 : bL = 0 := (mul_eq_zero.mp htb).resolve_left ht_pos.ne'
    nlinarith [habL]
  let L_H : ℝ := sInf PosPoles
  have hLH_ge : P_L.δ ≤ L_H := le_csInf hPos_ne hPos_lb
  have hLH_pos : 0 < L_H := lt_of_lt_of_le P_L.δ_pos hLH_ge
  have hLH_mem : L_H ∈ PosPoles := by
    refine ⟨hLH_pos, ?_⟩
    have hcl : IsClosed {t : ℝ | P_L.δ ≤ t ∧ ¬ IsRegularH S (G.γ t)} :=
      (isClosed_le continuous_const continuous_id).inter
        ((isOpen_isRegularH S).isClosed_compl.preimage G.γ_smooth.continuous)
    have hsub : PosPoles ⊆ {t : ℝ | P_L.δ ≤ t ∧ ¬ IsRegularH S (G.γ t)} :=
      fun t ht => ⟨hPos_lb t ht, ht.2⟩
    exact (hcl.closure_subset_iff.mpr hsub (csInf_mem_closure hPos_ne ⟨P_L.δ, hPos_lb⟩)).2
  have hopen_reg : ∀ t ∈ Set.Ioo 0 L_H, IsRegularH S (G.γ t) := fun t ⟨ht0, htL⟩ => by
    by_contra hnr
    have hge : L_H ≤ t := csInf_le ⟨P_L.δ, hPos_lb⟩ ⟨ht0, hnr⟩
    linarith
  obtain ⟨vR, ⟨P_R⟩⟩ := horizonPoleChart_exists S hLH_mem.2
  obtain ⟨aR, bR, habR, hγR_eq, hγR_refl⟩ := G.eq_poleChart P_R
  -- Step 3: Show `qH S (G.γ 0) ≠ qH S (G.γ L_H)` (else rotating at `G.γ L_H` reflects midpoint `L_H / 2`!).
  have hpoles_ne : qH S (G.γ 0) ≠ qH S (G.γ L_H) := by
    intro heq
    obtain ⟨α₁, α₂, hα⟩ := (qH_eq_iff S _ _).mp heq
    -- Push `G.vel 0` by `axialH α₁ α₂` to a unit orthogonal vector `w₁` at `G.γ L_H`:
    let w₁ : TangentSpace 𝓘(ℝ, Vec3) (G.γ L_H) :=
      (tangentSpaceCast 𝓘(ℝ, Vec3) _ _)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0))
    have hw₁_unit : (gH S).form (G.γ L_H) w₁ w₁ = 1 := by
      have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ 0) = p),
          (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0)))
            ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0))) = 1 := by
        rintro _ rfl
        exact (axialH_isom S α₁ α₂ (G.γ 0) (G.vel 0) (G.vel 0)).trans (G.unit_speed 0)
      exact h1 hα
    have hw₁_o1 : (gH S).form (G.γ L_H) w₁ (ΦH₁ S (G.γ L_H)) = 0 := by
      have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ 0) = p),
          (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0))) (ΦH₁ S p) = 0 := by
        rintro _ rfl
        rw [← mfderiv_axialH_ΦH₁ S α₁ α₂ (G.γ 0)]
        exact (axialH_isom S α₁ α₂ (G.γ 0) (G.vel 0) (ΦH₁ S (G.γ 0))).trans (G.orth₁ 0)
      exact h1 hα
    have hw₁_o2 : (gH S).form (G.γ L_H) w₁ (ΦH₂ S (G.γ L_H)) = 0 := by
      have h1 : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ 0) = p),
          (gH S).form p ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p)
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0))) (ΦH₂ S p) = 0 := by
        rintro _ rfl
        rw [← mfderiv_axialH_ΦH₂ S α₁ α₂ (G.γ 0)]
        exact (axialH_isom S α₁ α₂ (G.γ 0) (G.vel 0) (ΦH₂ S (G.γ 0))).trans (G.orth₂ 0)
      exact h1 hα
    obtain ⟨c₁, d₁, hcd₁, hw₁_eq⟩ := horizon_pole_orth_unit_decomp P_R hw₁_unit hw₁_o1 hw₁_o2
    obtain ⟨c₂, d₂, hcd₂, hw₂_eq⟩ := horizon_pole_orth_unit_decomp P_R (G.unit_speed L_H) (G.orth₁ L_H) (G.orth₂ L_H)
    obtain ⟨θ, hθ⟩ := rotPlane_exists_of_unit hcd₁ (-c₂, -d₂)
    have hsqrt1 : Real.sqrt ((-c₂) ^ 2 + (-d₂) ^ 2) = 1 := by
      have : (-c₂) ^ 2 + (-d₂) ^ 2 = 1 := by nlinarith [hcd₂]
      rw [this, Real.sqrt_one]
    rw [hsqrt1, one_mul, one_mul] at hθ
    let β₁ : ℝ := (vR.1 : ℝ) * θ + α₁
    let β₂ : ℝ := (vR.2 : ℝ) * θ + α₂
    have hfix_R : axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ) (G.γ L_H) = G.γ L_H :=
      (P_R.stab_iff _ _).mpr ⟨θ, 0, 0, by ring, by ring⟩
    have hβ_pt : axialH S β₁ β₂ (G.γ 0) = G.γ L_H := by
      dsimp only [β₁, β₂]; rw [axialH_add, hα, hfix_R]
    -- Compute `mfderiv (axialH β₁ β₂) (G.γ 0) (G.vel 0) = -G.vel L_H`:
    have hrot_w₁ : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ))
        (G.γ L_H) w₁ = -G.vel L_H := by
      have hlin : ∀ (x y c s : ℝ) (u v : TangentSpace 𝓘(ℝ, Vec3) (G.γ L_H)),
          x • (c • u + s • v) + y • ((-s) • u + c • v) =
          (c * x - s * y) • u + (s * x + c * y) • v := fun x y c s u v => by
        simp only [smul_add, neg_smul, smul_neg, smul_smul, sub_eq_add_neg, add_smul]
        rw [show x * c = c * x by ring, show x * s = s * x by ring,
            show y * s = s * y by ring, show y * c = c * y by ring]
        abel
      have h1 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ))
          (G.γ L_H) w₁ =
          (Real.cos θ * c₁ - Real.sin θ * d₁) • P_R.e₁ +
          (Real.sin θ * c₁ + Real.cos θ * d₁) • P_R.e₂ := by
        rw [hw₁_eq, map_add, map_smul, map_smul, P_R.rot_e₁ θ, P_R.rot_e₂ θ]
        exact hlin c₁ d₁ (Real.cos θ) (Real.sin θ) P_R.e₁ P_R.e₂
      have hc_eq : Real.cos θ * c₁ - Real.sin θ * d₁ = -c₂ := congrArg Prod.fst hθ
      have hd_eq : Real.sin θ * c₁ + Real.cos θ * d₁ = -d₂ := congrArg Prod.snd hθ
      rw [h1, hc_eq, hd_eq, hw₂_eq, neg_smul, neg_smul, ← neg_add]
    have hβ_vel : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S β₁ β₂) (G.γ 0) (G.vel 0) =
        (tangentSpaceCast 𝓘(ℝ, Vec3) _ _).symm ((-1 : ℝ) • G.vel L_H) := by
      have hcomp_f : axialH S β₁ β₂ = axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ) ∘ axialH S α₁ α₂ := by
        funext q; exact axialH_add S _ _ _ _ q
      have hsm : ∀ x y q, MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S x y) q := fun x y q =>
        ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
          (by simp) q
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
        (G.γ 0) (hsm ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ) (axialH S α₁ α₂ (G.γ 0)))
        (hsm α₁ α₂ (G.γ 0)) (G.vel 0)
      rw [← hcomp_f] at hc
      have hstep : ∀ {p : S.H} (hp : axialH S α₁ α₂ (G.γ 0) = p)
          (v : TangentSpace 𝓘(ℝ, Vec3) (axialH S α₁ α₂ (G.γ 0))),
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ))
            (axialH S α₁ α₂ (G.γ 0)) v =
          (tangentSpaceCast 𝓘(ℝ, Vec3) _ _).symm
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ)) p
              ((tangentSpaceCast 𝓘(ℝ, Vec3) _ p) v)) := by
        rintro _ rfl v; rfl
      have hfinal : ∀ {a b : S.H} (h : a = b) (v : TangentSpace 𝓘(ℝ, Vec3) b),
          (tangentSpaceCast 𝓘(ℝ, Vec3) a b).symm v = (tangentSpaceCast 𝓘(ℝ, Vec3) a b).symm v :=
        fun _ _ => rfl
      rw [hc, hstep hα, show (tangentSpaceCast 𝓘(ℝ, Vec3) _ (G.γ L_H))
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S α₁ α₂) (G.γ 0) (G.vel 0)) = w₁ from rfl, hrot_w₁]
      have hneg1 : (-1 : ℝ) • G.vel L_H = -G.vel L_H := neg_one_smul ℝ _
      rw [hneg1]; rfl
    have hrefl : ∀ s : ℝ, axialH S β₁ β₂ (G.γ (0 + s)) = G.γ (L_H - s) := fun s => by
      have h := axialH_geodesic_eq_shift S G.u₀ hβ_pt hβ_vel s
      dsimp only [OrthHorizonGeodesic.γ]
      simpa [sub_eq_add_neg] using h
    exact G.no_regular_reflection (hopen_reg ((0 + L_H) / 2) ⟨by linarith, by linarith⟩) hrefl
  -- Step 4: Bijectivity of `qH S ∘ G.γ` on `[0, L_H]` → homeomorphism `[0, L_H] ≃ₜ BH S`!
  have hinj_Icc : Set.InjOn (fun t : ℝ => qH S (G.γ t)) (Set.Icc 0 L_H) := by
    intro t₁ ht₁ t₂ ht₂ hq
    by_contra hne
    have hlt : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L_H ∧ qH S (G.γ a) = qH S (G.γ b) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨t₁, t₂, ht₁.1, h, ht₂.2, hq⟩
      · exact ⟨t₂, t₁, ht₂.1, h, ht₁.2, hq.symm⟩
    obtain ⟨a, b, ha0, hab, hbL, hqab⟩ := hlt
    rcases ha0.eq_or_lt with rfl | ha_pos
    · rcases hbL.eq_or_lt with rfl | hb_lt
      · exact hpoles_ne hqab
      · obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hqab
        exact hpole0 (by
          have := isRegularH_axialH S (-θ₁) (-θ₂) (hopen_reg b ⟨hab, hb_lt⟩)
          rwa [← hθ, ← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero] at this)
    · rcases hbL.eq_or_lt with rfl | hb_lt
      · obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hqab
        exact hLH_mem.2 (hθ ▸ isRegularH_axialH S θ₁ θ₂ (hopen_reg a ⟨ha_pos, hab⟩))
      · obtain ⟨α₁, α₂, σ, hσ, hshift⟩ := G.orbit_match_regular (hopen_reg b ⟨by linarith, hb_lt⟩) hqab
        rcases hσ with rfl | rfl
        · have h0 := hshift (-a)
          simp only [add_neg_cancel, one_mul] at h0
          exact hpole0 (by
            have := isRegularH_axialH S (-α₁) (-α₂) (hopen_reg (b + -a) ⟨by linarith, by linarith⟩)
            rwa [← h0, ← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero] at this)
        · exact G.no_regular_reflection (hopen_reg ((a + b) / 2) ⟨by linarith, by linarith⟩)
            (fun s => by simpa [sub_eq_add_neg] using hshift s)
  have hsurj_Icc : ∀ b : BH S, ∃ t ∈ Set.Icc 0 L_H, qH S (G.γ t) = b := by
    have hq_neg : ∀ t : ℝ, qH S (G.γ (-t)) = qH S (G.γ t) := fun t => by
      have h := hγL_refl t; simp only [zero_add, zero_sub] at h
      rw [← h, qH_axialH]
    have hq_per2L : ∀ t : ℝ, qH S (G.γ (t + 2 * L_H)) = qH S (G.γ t) := fun t => by
      have h1 : t + 2 * L_H = L_H + (L_H + t) := by ring
      have h2 : L_H - (L_H + t) = -t := by ring
      rw [h1, ← qH_axialH S ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi), hγR_refl (L_H + t), h2, hq_neg]
    have hq_per_z : ∀ (k : ℤ) (t : ℝ), qH S (G.γ (t + (k : ℝ) * (2 * L_H))) = qH S (G.γ t) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        have h1 : t + (↑(↑n + 1 : ℤ) : ℝ) * (2 * L_H) = (t + (n : ℝ) * (2 * L_H)) + 2 * L_H := by
          push_cast; ring
        rw [h1, hq_per2L]; exact ih t
      | pred n ih =>
        intro t
        have h1 : (t + (↑(-(n : ℤ) - 1) : ℝ) * (2 * L_H)) + 2 * L_H =
            t + (↑(-(n : ℤ)) : ℝ) * (2 * L_H) := by
          push_cast; ring
        rw [← hq_per2L, h1]; exact ih t
    intro b
    obtain ⟨t, rfl⟩ := G.qH_surjective b
    let k : ℤ := ⌊t / (2 * L_H)⌋
    let r : ℝ := t - (k : ℝ) * (2 * L_H)
    have h2L : 0 < 2 * L_H := by linarith
    have hr0 : 0 ≤ r := by
      have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * L_H))) h2L.le
      rw [div_mul_cancel₀ _ h2L.ne'] at h; dsimp only [r, k]; linarith
    have hr2L : r < 2 * L_H := by
      have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * L_H))) h2L
      rw [div_mul_cancel₀ _ h2L.ne'] at h; dsimp only [r, k]; linarith
    have hqr : qH S (G.γ r) = qH S (G.γ t) := by
      have h1 : r + (k : ℝ) * (2 * L_H) = t := by dsimp only [r]; ring
      rw [← hq_per_z k r, h1]
    by_cases hrL : r ≤ L_H
    · exact ⟨r, ⟨hr0, hrL⟩, hqr⟩
    · refine ⟨2 * L_H - r, ⟨by linarith, by linarith⟩, ?_⟩
      have h1 : 2 * L_H - r = L_H - (r - L_H) := by ring
      have h2 : L_H + (r - L_H) = r := by ring
      rw [h1, ← hγR_refl (r - L_H), qH_axialH, h2, hqr]
  let φ_Icc : Set.Icc 0 L_H → BH S := fun t => qH S (G.γ t.1)
  have hφ_bij : Function.Bijective φ_Icc :=
    ⟨fun a b hab => Subtype.ext (hinj_Icc a.2 b.2 hab),
     fun b => let ⟨t, ht, hqt⟩ := hsurj_Icc b; ⟨⟨t, ht⟩, hqt⟩⟩
  have hφ_cont : Continuous φ_Icc :=
    (horizonAction S).continuous_proj.comp (G.γ_smooth.continuous.comp continuous_subtype_val)
  let e_BH : Set.Icc 0 L_H ≃ₜ BH S :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_Icc hφ_bij) hφ_cont
  -- Step 5: Define `s : S.H → ℝ` and verify every field of `HorizonMeridianData S vL vR`!
  let s : S.H → ℝ := fun q => (e_BH.symm (qH S q)).1
  have hs_cont : Continuous s :=
    continuous_subtype_val.comp (e_BH.symm.continuous.comp (horizonAction S).continuous_proj)
  have hs_mem : ∀ q : S.H, s q ∈ Set.Icc 0 L_H := fun q => (e_BH.symm (qH S q)).2
  have hs_γ : ∀ t ∈ Set.Icc 0 L_H, s (G.γ t) = t := fun t ht => by
    have h1 : qH S (G.γ t) = e_BH ⟨t, ht⟩ := rfl
    dsimp only [s]; rw [h1, e_BH.symm_apply_apply]
  have hs_axial : ∀ (θ₁ θ₂ : ℝ) (q q' : S.H),
      S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q' → s q' = s q := fun θ₁ θ₂ q q' h => by
    have hq' : axialH S θ₁ θ₂ q = q' := horizonEmb_inj S ((horizonEmb_axialH S θ₁ θ₂ q).trans h)
    dsimp only [s]; rw [← hq', qH_axialH]
  have horbit_surj : ∀ q : S.H, ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ (S.horizonEmb (G.γ (s q))) = S.horizonEmb q := by
    intro q
    have hq_eq : qH S (G.γ (s q)) = qH S q := e_BH.apply_symm_apply (qH S q)
    obtain ⟨θ₁, θ₂, hθ⟩ := (qH_eq_iff S _ _).mp hq_eq
    exact ⟨θ₁, θ₂, (horizonEmb_axialH S θ₁ θ₂ _).symm.trans (congrArg S.horizonEmb hθ)⟩
  have hs_pole_left : ∀ q : S.H, s q = 0 →
      (vL.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (vL.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0 := fun q h0 => by
    obtain ⟨θ₁, θ₂, hθ⟩ := horbit_surj q
    rw [h0] at hθ
    have hq : axialH S θ₁ θ₂ (G.γ 0) = q := horizonEmb_inj S ((horizonEmb_axialH S θ₁ θ₂ _).trans hθ)
    have hvH : (vL.1 : ℝ) • ΦH₁ S q + (vL.2 : ℝ) • ΦH₂ S q = 0 := by
      rw [← hq, ← mfderiv_axialH_ΦH₁, ← mfderiv_axialH_ΦH₂, ← map_smul, ← map_smul, ← map_add,
        P_L.v_vanish, map_zero]
    rw [← mfderiv_horizonEmb_ΦH₁, ← mfderiv_horizonEmb_ΦH₂, ← map_smul, ← map_smul, ← map_add,
      hvH, map_zero]
  have hs_pole_right : ∀ q : S.H, s q = L_H →
      (vR.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (vR.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0 := fun q hL => by
    obtain ⟨θ₁, θ₂, hθ⟩ := horbit_surj q
    rw [hL] at hθ
    have hq : axialH S θ₁ θ₂ (G.γ L_H) = q := horizonEmb_inj S ((horizonEmb_axialH S θ₁ θ₂ _).trans hθ)
    have hvH : (vR.1 : ℝ) • ΦH₁ S q + (vR.2 : ℝ) • ΦH₂ S q = 0 := by
      rw [← hq, ← mfderiv_axialH_ΦH₁, ← mfderiv_axialH_ΦH₂, ← map_smul, ← map_smul, ← map_add,
        P_R.v_vanish, map_zero]
    rw [← mfderiv_horizonEmb_ΦH₁, ← mfderiv_horizonEmb_ΦH₂, ← map_smul, ← map_smul, ← map_add,
      hvH, map_zero]
  have hs_open_regular : ∀ q : S.H, s q ∈ Set.Ioo 0 L_H →
      ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ (S.horizonEmb q) + c 1 • S.Φ₂ (S.horizonEmb q) = 0 → c = 0 := by
    intro q hq
    obtain ⟨θ₁, θ₂, hθ⟩ := horbit_surj q
    have hq' : axialH S θ₁ θ₂ (G.γ (s q)) = q := horizonEmb_inj S ((horizonEmb_axialH S θ₁ θ₂ _).trans hθ)
    exact (isRegularH_iff_ambient S q).mp (hq' ▸ isRegularH_axialH S θ₁ θ₂ (hopen_reg (s q) hq))
  -- Step 6: Smoothness of `s` on the open regular locus `{q : S.H | s q ∈ Ioo 0 L_H}`!
  have hs_smooth_open : ContMDiffOn 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ s {q : S.H | s q ∈ Set.Ioo 0 L_H} := by
    intro q₀ hq₀
    let t₀ : ℝ := s q₀
    have ht₀_reg : IsRegularH S (G.γ t₀) := hopen_reg t₀ hq₀
    obtain ⟨θ₁₀, θ₂₀, hθ₀⟩ := horbit_surj q₀
    have hq₀_eq : axialH S θ₁₀ θ₂₀ (G.γ t₀) = q₀ :=
      horizonEmb_inj S ((horizonEmb_axialH S θ₁₀ θ₂₀ _).trans hθ₀)
    obtain ⟨R⟩ := horizonRegularChart_exists S ht₀_reg
    obtain ⟨σ, hσ, hγ_eq⟩ := G.eq_regularChart ht₀_reg R
    let pr3 : Fin 3 → (Vec3 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    let e3 : Fin 3 → Vec3 := fun i => EuclideanSpace.single i (1 : ℝ)
    let F3 : Vec3 → S.H := fun x => axialH S (θ₁₀ + pr3 0 x) (θ₂₀ + pr3 1 x) (R.sliceMap (pr3 2 x))
    have hF3_0 : F3 0 = q₀ := by
      dsimp only [F3, pr3]; simp only [map_zero, add_zero, R.sliceMap_zero]; exact hq₀_eq
    have hF3_sm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ F3 :=
      (axialH_smooth S).comp
        ((((contDiff_const.add (pr3 0).contDiff).contMDiff.prodMk
          (contDiff_const.add (pr3 1).contDiff).contMDiff)).prodMk
          (R.sliceMap_smooth.comp (pr3 2).contDiff.contMDiff))
    have hF3_bij : Function.Bijective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3 0) := by
      let F3₀ : Vec3 → S.H := fun x => axialH S (pr3 0 x) (pr3 1 x) (R.sliceMap (pr3 2 x))
      have hF3_comp : F3 = axialH S θ₁₀ θ₂₀ ∘ F3₀ := by
        funext x; dsimp only [F3, F3₀, Function.comp_apply]; rw [axialH_add]
      have hF3₀_sm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ F3₀ :=
        (axialH_smooth S).comp
          ((((pr3 0).contDiff.contMDiff.prodMk (pr3 1).contDiff.contMDiff)).prodMk
            (R.sliceMap_smooth.comp (pr3 2).contDiff.contMDiff))
      have hF3₀_bij : Function.Bijective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0) := by
        have heval : ∀ (i : Fin 3) (cur : ℝ → S.H),
            (fun r : ℝ => F3₀ (r • e3 i)) = cur →
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 i) =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) cur 0 (1 : ℝ) := fun i cur hcur => by
          have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun r : ℝ => r • e3 i) :=
            (contDiff_id.smul contDiff_const).contMDiff
          have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) 0
            (hF3₀_sm.mdifferentiable (by simp) _) (hlin.mdifferentiable (by simp) 0) (1 : ℝ)
          have hfd : HasFDerivAt (fun r : ℝ => r • e3 i)
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (e3 i)) 0 :=
            (hasFDerivAt_id 0).smul_const _
          have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun r : ℝ => r • e3 i) 0 (1 : ℝ) = e3 i := by
            rw [mfderiv_eq_fderiv, hfd.fderiv]; exact one_smul ℝ _
          rw [hv, zero_smul] at hc
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun r : ℝ => F3₀ (r • e3 i)) 0 1 = _ at hc
          rw [hcur] at hc; exact hc.symm
        have he0 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 0) = ΦH₁ S (G.γ t₀) :=
          heval 0 (fun r => axialH S r 0 (G.γ t₀)) (by
            funext r; simp [F3₀, pr3, e3, R.sliceMap_zero])
        have he1 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 1) = ΦH₂ S (G.γ t₀) :=
          heval 1 (fun r => axialH S 0 r (G.γ t₀)) (by
            funext r; simp [F3₀, pr3, e3, R.sliceMap_zero])
        have he2 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 2) = R.e_n := by
          rw [heval 2 R.sliceMap (by funext r; simp [F3₀, pr3, e3, axialH_zero])]
          have hrad : R.sliceMap = maximalGeodesic (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 (G.γ t₀) R.e_n) := by
            funext r; rw [R.sliceMap_eq]
            exact (exponential_radial (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 (G.γ t₀) R.e_n)
              (t := r) (by rw [geodesicComplete_H]; trivial)).2
          rw [hrad]
          have hinit := maximalGeodesic_initial (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 (G.γ t₀) R.e_n)
          exact eq_of_heq (TotalSpace.ext_iff.mp hinit).2
        have hinj : Function.Injective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0) := by
          rw [injective_iff_map_eq_zero]
          intro d hd
          let dV : Vec3 := d
          let c0 : ℝ := pr3 0 dV; let c1 : ℝ := pr3 1 dV; let c2 : ℝ := pr3 2 dV
          let u0 : TangentSpace 𝓘(ℝ, Vec3) (0 : Vec3) := e3 0
          let u1 : TangentSpace 𝓘(ℝ, Vec3) (0 : Vec3) := e3 1
          let u2 : TangentSpace 𝓘(ℝ, Vec3) (0 : Vec3) := e3 2
          let dT : TangentSpace 𝓘(ℝ, Vec3) (0 : Vec3) := d
          have hde : dT = c0 • u0 + c1 • u1 + c2 • u2 := by
            change dV = c0 • e3 0 + c1 • e3 1 + c2 • e3 2
            apply PiLp.ext; intro i; fin_cases i <;> simp [c0, c1, c2, pr3, e3]
          let LF := mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ (0 : Vec3)
          have hd' : LF dT = 0 := hd
          rw [hde] at hd'
          have hsum : LF (c0 • u0 + c1 • u1 + c2 • u2) =
              c0 • ΦH₁ S (G.γ t₀) + c1 • ΦH₂ S (G.γ t₀) + c2 • R.e_n := by
            rw [LF.map_add, LF.map_add, LF.map_smul, LF.map_smul, LF.map_smul]
            change c0 • mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 0) +
                c1 • mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 1) +
                c2 • mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) F3₀ 0 (e3 2) = _
            rw [he0, he1, he2]
            rfl
          rw [hsum] at hd'
          have hd'' : (c0 • ΦH₁ S (G.γ t₀) + c1 • ΦH₂ S (G.γ t₀) + c2 • R.e_n :
              TangentSpace 𝓘(ℝ, Vec3) (G.γ t₀)) = 0 := hd'
          have hd2 : c2 = 0 := by
            have h := congrArg (fun z => (gH S).form (G.γ t₀) R.e_n z) hd''
            simp only [map_add, map_smul, map_zero, smul_eq_mul, R.e_n_orth₁, R.e_n_orth₂, R.e_n_unit,
              mul_zero, zero_add, mul_one] at h
            exact h
          rw [hd2, zero_smul, add_zero] at hd''
          have h01 := ht₀_reg ![c0, c1] hd''
          change dV = 0
          apply PiLp.ext; intro i; fin_cases i
          · exact congrFun h01 0
          · exact congrFun h01 1
          · exact hd2
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hax_bij : Function.Bijective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁₀ θ₂₀) (F3₀ 0)) := by
        have hinj : Function.Injective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁₀ θ₂₀) (F3₀ 0)) := by
          rw [injective_iff_map_eq_zero]
          intro v hv; by_contra hne
          have hpos := gH_pos S (F3₀ 0) hne
          have h0 := axialH_isom S θ₁₀ θ₂₀ (F3₀ 0) v v
          rw [hv, map_zero] at h0; linarith
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hax_sm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (axialH S θ₁₀ θ₂₀) :=
        (axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
      rw [hF3_comp, mfderiv_comp (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) (x := (0 : Vec3))
        (hax_sm.mdifferentiable (by simp) _) (hF3₀_sm.mdifferentiable (by simp) 0)]
      exact hax_bij.comp hF3₀_bij
    obtain ⟨ρ₀, V_loc, F3_inv, hρ₀_pos, _, hV_open, hqV, _, _, hF3_left, hF3_right, _, hF3inv_sm, _⟩ :=
      local_diffeo_of_bijective_mfderiv (rfl : Module.finrank ℝ Vec3 = Module.finrank ℝ Vec3)
        isOpen_univ (Set.mem_univ (0 : Vec3)) hF3_sm.contMDiffOn hF3_bij
    rw [hF3_0] at hqV
    let η : ℝ := min (ρ₀ / 2) (min t₀ (L_H - t₀) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hρ₀_pos) (half_pos (lt_min hq₀.1 (sub_pos.mpr hq₀.2)))
    let W_q : Set S.H := V_loc ∩ F3_inv ⁻¹' Metric.ball (0 : Vec3) η
    have hWq_open : IsOpen W_q :=
      hF3inv_sm.continuousOn.isOpen_inter_preimage hV_open Metric.isOpen_ball
    have hWq_mem : q₀ ∈ W_q := by
      refine ⟨hqV, ?_⟩
      change F3_inv q₀ ∈ Metric.ball (0 : Vec3) η
      rw [← hF3_0, hF3_left 0 (Metric.mem_ball_self hρ₀_pos)]
      exact Metric.mem_ball_self hη_pos
    have hs_eq_on : ∀ q ∈ W_q, s q = t₀ + σ * pr3 2 (F3_inv q) := fun q ⟨hqV', hqη⟩ => by
      have hF : F3 (F3_inv q) = q := hF3_right q hqV'
      have hq_eq : qH S q = qH S (G.γ (t₀ + σ * pr3 2 (F3_inv q))) := by
        conv_lhs => rw [← hF]
        dsimp only [F3]; rw [qH_axialH, hγ_eq (σ * pr3 2 (F3_inv q))]
        have hσ2 : σ * (σ * pr3 2 (F3_inv q)) = pr3 2 (F3_inv q) := by rcases hσ with rfl | rfl <;> ring
        rw [hσ2]
      have hin : t₀ + σ * pr3 2 (F3_inv q) ∈ Set.Icc 0 L_H := by
        have h2 : |pr3 2 (F3_inv q)| < η := by
          have hnorm : ‖F3_inv q‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hqη
          exact lt_of_le_of_lt (PiLp.norm_apply_le (F3_inv q) 2) hnorm
        have hσ2 : |σ * pr3 2 (F3_inv q)| < η := by
          rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]; exact h2
        rw [abs_lt] at hσ2
        have hη1 : η ≤ t₀ / 2 := le_trans (min_le_right _ _) (by linarith [min_le_left t₀ (L_H - t₀)])
        have hη2 : η ≤ (L_H - t₀) / 2 := le_trans (min_le_right _ _) (by linarith [min_le_right t₀ (L_H - t₀)])
        exact ⟨by linarith, by linarith⟩
      dsimp only [s]; rw [hq_eq]
      exact hs_γ (t₀ + σ * pr3 2 (F3_inv q)) hin
    have hsm_rhs : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ (fun q : S.H => t₀ + σ * pr3 2 (F3_inv q)) q₀ :=
      ((contDiff_const.add (contDiff_const.mul (pr3 2).contDiff)).contMDiff.contMDiffAt).comp q₀
        (hF3inv_sm.contMDiffAt (hV_open.mem_nhds hqV))
    exact (hsm_rhs.congr_of_eventuallyEq (Filter.eventually_of_mem (hWq_open.mem_nhds hWq_mem) hs_eq_on)).contMDiffWithinAt
  -- Step 7: Package `HorizonMeridianData S vL vR`!
  refine ⟨vL, vR, P_L.v_prim, P_R.v_prim, ⟨{
    L_H := L_H
    L_H_pos := hLH_pos
    ε := min P_L.δ P_R.δ
    ε_pos := lt_min P_L.δ_pos P_R.δ_pos
    s := s
    s_cont := hs_cont
    s_mem := hs_mem
    s_smooth_open := hs_smooth_open
    s_axial := hs_axial
    s_pole_left := hs_pole_left
    s_pole_right := hs_pole_right
    s_open_regular := hs_open_regular
    γ := G.γ
    γ_smooth := G.γ_smooth.contMDiffOn
    s_γ := hs_γ
    orbit_surj := horbit_surj
    γ_orth₁ := fun t _ => (G.ambient_props t).1
    γ_orth₂ := fun t _ => (G.ambient_props t).2.1
    γ_unit_speed := fun t _ => (G.ambient_props t).2.2
    γ_reflect_left := fun t _ => by
      have h := hγL_refl t; simp only [zero_add, zero_sub] at h
      rw [← horizonEmb_axialH, h]
    γ_reflect_right := fun t _ => by
      rw [← horizonEmb_axialH, hγR_refl t] }⟩⟩

end ExistsHorizonMeridian

/-! ## Section 4: Meridian Combinators and `U(1)²`-Equivariant Homeomorphism to `TorusGluedSpace` -/

section MeridianCombinatorsAndHomeo

/-- Negate the left pole vector `vL ↦ -vL` in `HorizonMeridianData`. -/
def HorizonMeridianData.negLeft {S : SmoothVacuumBlackHoleExterior} {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) : HorizonMeridianData S (-vL.1, -vL.2) vR where
  L_H := hm.L_H
  L_H_pos := hm.L_H_pos
  ε := hm.ε
  ε_pos := hm.ε_pos
  s := hm.s
  s_cont := hm.s_cont
  s_mem := hm.s_mem
  s_smooth_open := hm.s_smooth_open
  s_axial := hm.s_axial
  s_pole_left := fun q h0 => by
    have h := hm.s_pole_left q h0
    simp only [Int.cast_neg, neg_smul, ← neg_add, h, neg_zero]
  s_pole_right := hm.s_pole_right
  s_open_regular := hm.s_open_regular
  γ := hm.γ
  γ_smooth := hm.γ_smooth
  s_γ := hm.s_γ
  orbit_surj := hm.orbit_surj
  γ_orth₁ := hm.γ_orth₁
  γ_orth₂ := hm.γ_orth₂
  γ_unit_speed := hm.γ_unit_speed
  γ_reflect_left := fun t ht => by
    have h1 : ((-vL.1 : ℤ) : ℝ) * Real.pi = (vL.1 : ℝ) * Real.pi + (-vL.1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 : ((-vL.2 : ℤ) : ℝ) * Real.pi = (vL.2 : ℝ) * Real.pi + (-vL.2 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h1, h2, periodic_z_action S.axialFlow S.axial_period₁ S.axial_period₂]
    exact hm.γ_reflect_left t ht
  γ_reflect_right := hm.γ_reflect_right

/-- Negate the right pole vector `vR ↦ -vR` in `HorizonMeridianData`. -/
def HorizonMeridianData.negRight {S : SmoothVacuumBlackHoleExterior} {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) : HorizonMeridianData S vL (-vR.1, -vR.2) where
  L_H := hm.L_H
  L_H_pos := hm.L_H_pos
  ε := hm.ε
  ε_pos := hm.ε_pos
  s := hm.s
  s_cont := hm.s_cont
  s_mem := hm.s_mem
  s_smooth_open := hm.s_smooth_open
  s_axial := hm.s_axial
  s_pole_left := hm.s_pole_left
  s_pole_right := fun q hL => by
    have h := hm.s_pole_right q hL
    simp only [Int.cast_neg, neg_smul, ← neg_add, h, neg_zero]
  s_open_regular := hm.s_open_regular
  γ := hm.γ
  γ_smooth := hm.γ_smooth
  s_γ := hm.s_γ
  orbit_surj := hm.orbit_surj
  γ_orth₁ := hm.γ_orth₁
  γ_orth₂ := hm.γ_orth₂
  γ_unit_speed := hm.γ_unit_speed
  γ_reflect_left := hm.γ_reflect_left
  γ_reflect_right := fun t ht => by
    have h1 : ((-vR.1 : ℤ) : ℝ) * Real.pi = (vR.1 : ℝ) * Real.pi + (-vR.1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 : ((-vR.2 : ℤ) : ℝ) * Real.pi = (vR.2 : ℝ) * Real.pi + (-vR.2 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h1, h2, periodic_z_action S.axialFlow S.axial_period₁ S.axial_period₂]
    exact hm.γ_reflect_right t ht

private theorem mfderiv_horizonEmb_rev (S : SmoothVacuumBlackHoleExterior)
    {γ : ℝ → S.H} {L t : ℝ}
    (hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ γ) (L - t)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ fun r : ℝ => γ (L - r)) t (1 : ℝ) =
      -mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) (L - t) (1 : ℝ) := by
  have heq_fn : (S.horizonEmb ∘ fun r : ℝ => γ (L - r)) =
      (S.horizonEmb ∘ γ) ∘ (fun r : ℝ => (-1 : ℝ) * r + L) := by
    funext r; simp only [Function.comp_apply]; congr 2; ring
  have hpt : (-1 : ℝ) * t + L = L - t := by ring
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) ((-1 : ℝ) * t + L) := by
    rw [hpt]; exact hsm.mdifferentiableAt (by simp)
  have h1 := curveVelocity_affine_comp (E := Coord5) (a := -1) (b := L) (t := t) hmd
  rw [← heq_fn] at h1
  have h2 : ∀ {s : ℝ} (hs : s = L - t),
      ((-1 : ℝ) • curveVelocity (I := 𝓘(ℝ, Coord5)) (S.horizonEmb ∘ γ) s :
        TangentSpace 𝓘(ℝ, Coord5) ((S.horizonEmb ∘ γ) s)) =
      (tangentSpaceCast 𝓘(ℝ, Coord5) _ _).symm
        (-mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) (L - t) (1 : ℝ)) := by
    rintro _ rfl
    exact neg_one_smul ℝ _
  have h3 : (curveVelocity (I := 𝓘(ℝ, Coord5)) (S.horizonEmb ∘ fun r : ℝ => γ (L - r)) t :
      Coord5) =
      ((-mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) (L - t) (1 : ℝ)) : Coord5) := by
    have ha := congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) _ => (v : Coord5)) h1
    have hb := congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) _ => (v : Coord5)) (h2 hpt)
    exact ha.trans hb
  exact h3

/-- Reverse the meridian orientation `s ↦ L_H - s`, swapping `(vL, vR) ↦ (vR, vL)`. -/
def HorizonMeridianData.reverse {S : SmoothVacuumBlackHoleExterior} {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) : HorizonMeridianData S vR vL where
  L_H := hm.L_H
  L_H_pos := hm.L_H_pos
  ε := hm.ε
  ε_pos := hm.ε_pos
  s := fun q => hm.L_H - hm.s q
  s_cont := continuous_const.sub hm.s_cont
  s_mem := fun q => ⟨by linarith [(hm.s_mem q).2], by linarith [(hm.s_mem q).1]⟩
  s_smooth_open := fun q hq => by
    have hq' : hm.s q ∈ Set.Ioo 0 hm.L_H := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have ho : IsOpen {p : S.H | hm.s p ∈ Set.Ioo 0 hm.L_H} := isOpen_Ioo.preimage hm.s_cont
    have hsm : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ hm.s q :=
      (hm.s_smooth_open q hq').contMDiffAt (ho.mem_nhds hq')
    exact ((contDiff_const.sub contDiff_id).contMDiff.contMDiffAt.comp q hsm).contMDiffWithinAt
  s_axial := fun θ₁ θ₂ q q' h => by rw [hm.s_axial θ₁ θ₂ q q' h]
  s_pole_left := fun q h0 => hm.s_pole_right q (by linarith)
  s_pole_right := fun q hL => hm.s_pole_left q (by linarith)
  s_open_regular := fun q hq => hm.s_open_regular q ⟨by linarith [hq.2], by linarith [hq.1]⟩
  γ := fun t => hm.γ (hm.L_H - t)
  γ_smooth := hm.γ_smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  s_γ := fun t ht => by
    have h := hm.s_γ (hm.L_H - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  orbit_surj := fun q => by
    have h : hm.L_H - (hm.L_H - hm.s q) = hm.s q := by ring
    rw [h]; exact hm.orbit_surj q
  γ_orth₁ := fun t ht => by
    have ht' : hm.L_H - t ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ hm.γ) (hm.L_H - t) :=
      ((horizonEmb_contMDiff S).contMDiffAt).comp (hm.L_H - t)
        ((hm.γ_smooth _ ht').contMDiffAt (isOpen_Ioo.mem_nhds ht'))
    rw [mfderiv_horizonEmb_rev S hsm, map_neg, neg_apply, hm.γ_orth₁ _ ht', neg_zero]
  γ_orth₂ := fun t ht => by
    have ht' : hm.L_H - t ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ hm.γ) (hm.L_H - t) :=
      ((horizonEmb_contMDiff S).contMDiffAt).comp (hm.L_H - t)
        ((hm.γ_smooth _ ht').contMDiffAt (isOpen_Ioo.mem_nhds ht'))
    rw [mfderiv_horizonEmb_rev S hsm, map_neg, neg_apply, hm.γ_orth₂ _ ht', neg_zero]
  γ_unit_speed := fun t ht => by
    have ht' : hm.L_H - t ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ hm.γ) (hm.L_H - t) :=
      ((horizonEmb_contMDiff S).contMDiffAt).comp (hm.L_H - t)
        ((hm.γ_smooth _ ht').contMDiffAt (isOpen_Ioo.mem_nhds ht'))
    rw [mfderiv_horizonEmb_rev S hsm]
    simp only [map_neg, neg_apply, neg_neg]
    exact hm.γ_unit_speed _ ht'
  γ_reflect_left := fun t ht => by
    have h1 : hm.L_H - t = hm.L_H + (-t) := by ring
    have h2 : hm.L_H - (-t) = hm.L_H - (-t) := rfl
    rw [h1]; exact hm.γ_reflect_right (-t) (by simpa using ht)
  γ_reflect_right := fun t ht => by
    have h1 : hm.L_H - (hm.L_H + t) = -t := by ring
    have h2 : hm.L_H - (hm.L_H - t) = t := by ring
    rw [h1, h2]
    have h := hm.γ_reflect_left (-t) (by simpa using ht)
    simpa using h

/-- Helper: two collinear primitive integer vectors agree up to sign. -/
theorem primitive_eq_pm_of_det_zero {u v : ℤ × ℤ} (hu : PrimitiveLatticeVec u)
    (hv : PrimitiveLatticeVec v) (hdet : u.1 * v.2 - u.2 * v.1 = 0) :
    u = v ∨ u = (-v.1, -v.2) := by
  have heq : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp hdet
  have hcop_u : IsCoprime u.1 u.2 := Int.isCoprime_iff_gcd_eq_one.mpr hu
  have hcop_v : IsCoprime v.1 v.2 := Int.isCoprime_iff_gcd_eq_one.mpr hv
  have hdvd1 : u.1 ∣ v.1 := hcop_u.dvd_of_dvd_mul_left ⟨v.2, by linarith⟩
  have hdvd2 : v.1 ∣ u.1 := hcop_v.dvd_of_dvd_mul_left ⟨u.2, by linarith⟩
  rcases Int.associated_iff.mp (associated_of_dvd_dvd hdvd1 hdvd2) with h1 | h1
  · by_cases hu1 : u.1 = 0
    · have hv1 : v.1 = 0 := by linarith
      have hu2_abs : u.2.natAbs = 1 := by simpa [PrimitiveLatticeVec, hu1] using hu
      have hv2_abs : v.2.natAbs = 1 := by simpa [PrimitiveLatticeVec, hv1] using hv
      rcases Int.natAbs_eq_iff.mp hu2_abs with hu2 | hu2 <;>
        rcases Int.natAbs_eq_iff.mp hv2_abs with hv2 | hv2
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · left; exact Prod.ext (by omega) (by omega)
    · have h2 : u.2 = v.2 := mul_left_cancel₀ hu1 (by rw [heq, h1]; ring)
      left; exact Prod.ext h1 h2
  · by_cases hu1 : u.1 = 0
    · have hv1 : v.1 = 0 := by linarith
      have hu2_abs : u.2.natAbs = 1 := by simpa [PrimitiveLatticeVec, hu1] using hu
      have hv2_abs : v.2.natAbs = 1 := by simpa [PrimitiveLatticeVec, hv1] using hv
      rcases Int.natAbs_eq_iff.mp hu2_abs with hu2 | hu2 <;>
        rcases Int.natAbs_eq_iff.mp hv2_abs with hv2 | hv2
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · left; exact Prod.ext (by omega) (by omega)
    · have h2 : u.2 = -v.2 := mul_left_cancel₀ hu1 (by rw [h1] at heq ⊢; ring_nf at heq ⊢; linarith)
      right; exact Prod.ext h1 h2

/-- Helper: `Bridges.Torus2Action S.H` induced by `axialH S`. -/
def horizonTorus2Action (S : SmoothVacuumBlackHoleExterior) : Bridges.Torus2Action S.H where
  act g q :=
    Quotient.liftOn₂ g.1 g.2 (fun θ₁ θ₂ => axialH S θ₁ θ₂ q) fun a₁ a₂ b₁ b₂ h1 h2 => by
      have h1' : -a₁ + b₁ ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
        QuotientAddGroup.leftRel_apply.mp h1
      have h2' : -a₂ + b₂ ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
        QuotientAddGroup.leftRel_apply.mp h2
      rcases h1' with ⟨m, hm⟩
      rcases h2' with ⟨n, hn⟩
      have hb1 : b₁ = a₁ + (m : ℝ) * (2 * Real.pi) := by
        change m • (2 * Real.pi) = -a₁ + b₁ at hm
        rw [zsmul_eq_mul] at hm; linarith
      have hb2 : b₂ = a₂ + (n : ℝ) * (2 * Real.pi) := by
        change n • (2 * Real.pi) = -a₂ + b₂ at hn
        rw [zsmul_eq_mul] at hn; linarith
      rw [hb1, hb2, periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S)]
  act_zero q := axialH_zero S q
  act_add g₁ g₂ q := by
    rcases g₁ with ⟨a₁, a₂⟩; rcases g₂ with ⟨b₁, b₂⟩
    induction a₁ using QuotientAddGroup.induction_on with
    | H θ₁ =>
      induction a₂ using QuotientAddGroup.induction_on with
      | H θ₂ =>
        induction b₁ using QuotientAddGroup.induction_on with
        | H ψ₁ =>
          induction b₂ using QuotientAddGroup.induction_on with
          | H ψ₂ => exact axialH_add S θ₁ θ₂ ψ₁ ψ₂ q
  continuous_act := by
    let q₁ : ℝ → Bridges.S1 := QuotientAddGroup.mk
    have hq₁ : IsOpenQuotientMap q₁ := QuotientAddGroup.isOpenQuotientMap_mk
    have hq₂ : IsOpenQuotientMap (Prod.map q₁ q₁) := hq₁.prodMap hq₁
    have hq₃ : IsOpenQuotientMap (Prod.map (Prod.map q₁ q₁) (id : S.H → S.H)) :=
      hq₂.prodMap IsOpenQuotientMap.id
    rw [hq₃.isQuotientMap.continuous_iff]
    exact (axialH_smooth S).continuous

/-- **Equivariant Horizon Homeomorphism from any `HorizonMeridianData S vL vR`:**
constructs `e : S.H ≃ₜ TorusGluedSpace vL vR` intertwining `torusGluedAct vL vR` with `S.axialFlow`
via `Bridges.equivariant_homeomorph_of_global_section` and `bridgesTorusGluedEquiv`. -/
theorem horizonHomeo_of_meridian {S : SmoothVacuumBlackHoleExterior} {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) :
    ∃ e : S.H ≃ₜ TorusGluedSpace vL vR,
      ∀ (θ₁ θ₂ : ℝ) (q : S.H),
        S.horizonEmb (e.symm (torusGluedAct vL vR θ₁ θ₂ (e q))) =
          S.axialFlow θ₁ θ₂ (S.horizonEmb q) := by
  let A := horizonTorus2Action S
  have hact_mk : ∀ (θ₁ θ₂ : ℝ) (q : S.H),
      A.act (((θ₁ : Bridges.S1), (θ₂ : Bridges.S1)) : Bridges.Torus2) q = axialH S θ₁ θ₂ q :=
    fun _ _ _ => rfl
  -- Helper: stabilizer of a pole `x` where `v · Φ = 0` is `Bridges.circleSubgroup v`.
  have hstab_pole : ∀ (v : ℤ × ℤ), PrimitiveLatticeVec v → ∀ x : S.H,
      (v.1 : ℝ) • S.Φ₁ (S.horizonEmb x) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb x) = 0 →
      ∀ g : Bridges.Torus2, A.act g x = x ↔ g ∈ Bridges.circleSubgroup v := by
    intro v hv x hv0
    have hvH : (v.1 : ℝ) • ΦH₁ S x + (v.2 : ℝ) • ΦH₂ S x = 0 := by
      apply mfderiv_horizonEmb_inj S x
      rw [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
      exact hv0
    have hv_ne : v ≠ (0, 0) := fun h0 => by rw [h0] at hv; simp [PrimitiveLatticeVec] at hv
    have hnotreg : ¬ IsRegularH S x := fun hreg => by
      have hc := hreg ![(v.1 : ℝ), (v.2 : ℝ)] (by simpa using hvH)
      have h1r : (v.1 : ℝ) = 0 := congrFun hc 0
      have h2r : (v.2 : ℝ) = 0 := congrFun hc 1
      have h1 : v.1 = 0 := by exact_mod_cast h1r
      have h2 : v.2 = 0 := by exact_mod_cast h2r
      exact hv_ne (Prod.ext h1 h2)
    obtain ⟨v', ⟨P⟩⟩ := horizonPoleChart_exists S hnotreg
    have hdet : v'.1 * v.2 - v'.2 * v.1 = 0 := by
      have h1 : ((v'.1 * v.2 - v'.2 * v.1 : ℤ) : ℝ) • ΦH₁ S x = 0 := by
        have ha := congrArg (fun z => (v.2 : ℝ) • z) P.v_vanish
        have hb := congrArg (fun z => (v'.2 : ℝ) • z) hvH
        simp only [smul_add, smul_smul, smul_zero] at ha hb
        have hsub : (((v.2 : ℝ) * (v'.1 : ℝ)) • ΦH₁ S x + ((v.2 : ℝ) * (v'.2 : ℝ)) • ΦH₂ S x) -
            (((v'.2 : ℝ) * (v.1 : ℝ)) • ΦH₁ S x + ((v'.2 : ℝ) * (v.2 : ℝ)) • ΦH₂ S x) = 0 := by
          rw [ha, hb, sub_self]
        have hsimp : ((v.2 : ℝ) * (v'.1 : ℝ) - (v'.2 : ℝ) * (v.1 : ℝ)) • ΦH₁ S x = 0 := by
          rw [sub_smul]
          have hcomm : (v.2 : ℝ) * (v'.2 : ℝ) = (v'.2 : ℝ) * (v.2 : ℝ) := mul_comm _ _
          rw [hcomm] at hsub
          abel_nf at hsub ⊢; exact hsub
        push_cast; convert hsimp using 2; ring
      have h2 : ((v'.1 * v.2 - v'.2 * v.1 : ℤ) : ℝ) • ΦH₂ S x = 0 := by
        have ha := congrArg (fun z => (v'.1 : ℝ) • z) hvH
        have hb := congrArg (fun z => (v.1 : ℝ) • z) P.v_vanish
        simp only [smul_add, smul_smul, smul_zero] at ha hb
        have hsub : (((v'.1 : ℝ) * (v.1 : ℝ)) • ΦH₁ S x + ((v'.1 : ℝ) * (v.2 : ℝ)) • ΦH₂ S x) -
            (((v.1 : ℝ) * (v'.1 : ℝ)) • ΦH₁ S x + ((v.1 : ℝ) * (v'.2 : ℝ)) • ΦH₂ S x) = 0 := by
          rw [ha, hb, sub_self]
        have hsimp : ((v'.1 : ℝ) * (v.2 : ℝ) - (v.1 : ℝ) * (v'.2 : ℝ)) • ΦH₂ S x = 0 := by
          rw [sub_smul]
          have hcomm : (v'.1 : ℝ) * (v.1 : ℝ) = (v.1 : ℝ) * (v'.1 : ℝ) := mul_comm _ _
          rw [hcomm] at hsub
          abel_nf at hsub ⊢; exact hsub
        push_cast; convert hsimp using 2; ring
      rcases horizon_ΦH_not_both_zero S x with hne1 | hne2
      · exact_mod_cast (smul_eq_zero.mp h1).resolve_right hne1
      · exact_mod_cast (smul_eq_zero.mp h2).resolve_right hne2
    have hv'_pm := primitive_eq_pm_of_det_zero P.v_prim hv hdet
    rintro ⟨g₁, g₂⟩
    induction g₁ using QuotientAddGroup.induction_on with
    | H θ₁ =>
      induction g₂ using QuotientAddGroup.induction_on with
      | H θ₂ =>
        rw [hact_mk, P.stab_iff]
        have hmem_iff : ∀ u : ℤ × ℤ,
            ((((θ₁ : Bridges.S1), (θ₂ : Bridges.S1)) : Bridges.Torus2) ∈ Bridges.circleSubgroup u) ↔
            ∃ (θ : ℝ) (m n : ℤ), θ₁ = (u.1 : ℝ) * θ + (m : ℝ) * (2 * Real.pi) ∧
              θ₂ = (u.2 : ℝ) * θ + (n : ℝ) * (2 * Real.pi) := fun u => by
          constructor
          · rintro ⟨θ, hθ⟩
            have h1 : (θ₁ : Bridges.S1) = (((u.1 : ℝ) * θ : ℝ) : Bridges.S1) := congrArg Prod.fst hθ
            have h2 : (θ₂ : Bridges.S1) = (((u.2 : ℝ) * θ : ℝ) : Bridges.S1) := congrArg Prod.snd hθ
            rw [QuotientAddGroup.eq] at h1 h2
            rcases h1 with ⟨m, hm⟩; rcases h2 with ⟨n, hn⟩
            change m • (2 * Real.pi) = -θ₁ + (u.1 : ℝ) * θ at hm
            change n • (2 * Real.pi) = -θ₂ + (u.2 : ℝ) * θ at hn
            rw [zsmul_eq_mul] at hm hn
            exact ⟨θ, -m, -n, by push_cast; linarith, by push_cast; linarith⟩
          · rintro ⟨θ, m, n, h1, h2⟩
            refine ⟨θ, Prod.ext ?_ ?_⟩
            · change (θ₁ : Bridges.S1) = (((u.1 : ℝ) * θ : ℝ) : Bridges.S1)
              rw [QuotientAddGroup.eq]; exact ⟨-m, by change (-m) • (2 * Real.pi) = _; rw [zsmul_eq_mul]; push_cast; linarith⟩
            · change (θ₂ : Bridges.S1) = (((u.2 : ℝ) * θ : ℝ) : Bridges.S1)
              rw [QuotientAddGroup.eq]; exact ⟨-n, by change (-n) • (2 * Real.pi) = _; rw [zsmul_eq_mul]; push_cast; linarith⟩
        rw [hmem_iff v]
        rcases hv'_pm with rfl | hneg
        · rfl
        · rw [hneg]
          constructor
          · rintro ⟨θ, m, n, h1, h2⟩; refine ⟨-θ, m, n, ?_, ?_⟩ <;> (push_cast at h1 h2 ⊢; linarith)
          · rintro ⟨θ, m, n, h1, h2⟩; refine ⟨-θ, m, n, ?_, ?_⟩ <;> (push_cast at h1 h2 ⊢; linarith)
  -- Build `Bridges.CohomogeneityOnePolarData S.H A vL vR` and global section `σ : [0, 1] → S.H`!
  let D : Bridges.CohomogeneityOnePolarData S.H A vL vR := {
    proj := fun x => ⟨hm.s x / hm.L_H,
      ⟨div_nonneg (hm.s_mem x).1 hm.L_H_pos.le,
       (div_le_one hm.L_H_pos).mpr (hm.s_mem x).2⟩⟩
    continuous_proj := (hm.s_cont.div_const hm.L_H).subtype_mk _
    surjective_proj := fun t => by
      refine ⟨hm.γ (t.1 * hm.L_H), Subtype.ext ?_⟩
      change hm.s (hm.γ (t.1 * hm.L_H)) / hm.L_H = t.1
      rw [hm.s_γ (t.1 * hm.L_H) ⟨mul_nonneg t.2.1 hm.L_H_pos.le, by nlinarith [t.2.2, hm.L_H_pos]⟩,
        mul_div_cancel_right₀ _ hm.L_H_pos.ne']
    proj_invariant := fun g x => by
      rcases g with ⟨g₁, g₂⟩
      induction g₁ using QuotientAddGroup.induction_on with
      | H θ₁ =>
        induction g₂ using QuotientAddGroup.induction_on with
        | H θ₂ =>
          apply Subtype.ext
          change hm.s (axialH S θ₁ θ₂ x) / hm.L_H = hm.s x / hm.L_H
          rw [hm.s_axial θ₁ θ₂ x (axialH S θ₁ θ₂ x) (horizonEmb_axialH S θ₁ θ₂ x).symm]
    orbit_fiber := fun x y hxy => by
      have hs_eq : hm.s x = hm.s y := by
        have h : hm.s x / hm.L_H = hm.s y / hm.L_H := congrArg Subtype.val hxy
        exact (div_left_inj' hm.L_H_pos.ne').mp h
      obtain ⟨α₁, α₂, hα⟩ := hm.orbit_surj x
      obtain ⟨β₁, β₂, hβ⟩ := hm.orbit_surj y
      rw [← hs_eq] at hβ
      refine ⟨(((β₁ - α₁ : ℝ) : Bridges.S1), ((β₂ - α₂ : ℝ) : Bridges.S1)), ?_⟩
      rw [hact_mk]
      apply horizonEmb_inj S
      rw [horizonEmb_axialH, ← hα, ← S.axial_add]
      have h1 : β₁ - α₁ + α₁ = β₁ := by ring
      have h2 : β₂ - α₂ + α₂ = β₂ := by ring
      rw [h1, h2, hβ]
    stab_interior := fun x hx0 hx1 g hgx => by
      have hs_oo : hm.s x ∈ Set.Ioo 0 hm.L_H := by
        change 0 < hm.s x / hm.L_H at hx0
        change hm.s x / hm.L_H < 1 at hx1
        exact ⟨(div_pos_iff_of_pos_right hm.L_H_pos).mp hx0,
          (div_lt_one hm.L_H_pos).mp hx1⟩
      have hreg : IsRegularH S x := (isRegularH_iff_ambient S x).mpr (hm.s_open_regular x hs_oo)
      rcases g with ⟨g₁, g₂⟩
      induction g₁ using QuotientAddGroup.induction_on with
      | H θ₁ =>
        induction g₂ using QuotientAddGroup.induction_on with
        | H θ₂ =>
          rw [hact_mk] at hgx
          obtain ⟨m, n, hm_eq, hn_eq⟩ := horizon_regular_stab_trivial S hreg hgx
          ext
          · change (θ₁ : Bridges.S1) = ((0 : ℝ) : Bridges.S1)
            rw [QuotientAddGroup.eq]; exact ⟨-m, by change (-m) • (2 * Real.pi) = _; rw [zsmul_eq_mul]; push_cast; linarith⟩
          · change (θ₂ : Bridges.S1) = ((0 : ℝ) : Bridges.S1)
            rw [QuotientAddGroup.eq]; exact ⟨-n, by change (-n) • (2 * Real.pi) = _; rw [zsmul_eq_mul]; push_cast; linarith⟩
    stab_left := fun x hx0 =>
      hstab_pole vL hvL x (hm.s_pole_left x ((div_eq_zero_iff.mp hx0).resolve_right hm.L_H_pos.ne'))
    stab_right := fun x hx1 =>
      hstab_pole vR hvR x (hm.s_pole_right x ((div_eq_one_iff_eq hm.L_H_pos.ne').mp hx1)) }
  let σ : Set.Icc (0 : ℝ) 1 → S.H := fun t => hm.γ (t.1 * hm.L_H)
  have hσ_cont : Continuous σ := by
    refine hm.γ_smooth.continuousOn.comp_continuous (continuous_subtype_val.mul continuous_const) fun t => ?_
    exact ⟨by linarith [mul_nonneg t.2.1 hm.L_H_pos.le, hm.ε_pos],
      by nlinarith [t.2.2, hm.L_H_pos, hm.ε_pos]⟩
  have hσ_sec : ∀ t : Set.Icc (0 : ℝ) 1, D.proj (σ t) = t := fun t => by
    apply Subtype.ext
    change hm.s (hm.γ (t.1 * hm.L_H)) / hm.L_H = t.1
    rw [hm.s_γ (t.1 * hm.L_H) ⟨mul_nonneg t.2.1 hm.L_H_pos.le, by nlinarith [t.2.2, hm.L_H_pos]⟩,
      mul_div_cancel_right₀ _ hm.L_H_pos.ne']
  obtain ⟨e_br, he_eq, _⟩ := Bridges.equivariant_homeomorph_of_global_section D σ hσ_cont hσ_sec
  let e : S.H ≃ₜ TorusGluedSpace vL vR := e_br.trans (bridgesTorusGluedEquiv vL vR)
  refine ⟨e, fun θ₁ θ₂ q => ?_⟩
  have h1 : e (axialH S θ₁ θ₂ q) = torusGluedAct vL vR θ₁ θ₂ (e q) := by
    dsimp only [e]; simp only [Homeomorph.trans_apply]
    rw [← hact_mk θ₁ θ₂ q, he_eq, bridgesTorusGluedEquiv_act]
  have h2 : e.symm (torusGluedAct vL vR θ₁ θ₂ (e q)) = axialH S θ₁ θ₂ q := by
    rw [← h1, e.symm_apply_apply]
  rw [h2, horizonEmb_axialH]

end MeridianCombinatorsAndHomeo

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
