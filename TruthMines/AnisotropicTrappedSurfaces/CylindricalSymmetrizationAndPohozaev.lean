module

public import TruthMines.AnisotropicTrappedSurfaces.PolarReductionAndKLRDeformation
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical Orthonormal-Frame Symmetrization and Universal Pohozaev Bound on `S²`

This module establishes **Headline Theorem 4** (`universal_single_cap_phi_lower_bound` and
`universal_single_cap_radius_upper_bound`): for **every** (not necessarily axisymmetric)
`R ∈ C²(S²)` with `R > 0` satisfying the Klainerman–Luk–Rodnianski trapped-surface inequality
`klrRadiusOp R (ω) < (1 / 2) M₀(ω)` on `(S², γ₀)` with `M₀ ≤ M_star` on `S²` and `M₀ ≤ 0` outside
the closed geodesic cap `B̄_p(ε)` (`ε ∈ (0, π/2]`),
`min_{S²} R ≤ R(-p) < M_star sin⁴(ε/2) / (3 cos²(ε/2))`
(equivalently `e^{φ(-p)} > 3 cos²(ε/2) / (M_star sin⁴(ε/2))`).

Matched against **Headline Theorem 1** (`e^{φ(-p)} ≤ (3 + η) / (M_star sin⁴(ε/2) cos²(ε/2))`), this
certifies that both the critical scaling `sin⁻⁴(ε/2) ~ 16 ε⁻⁴` and the leading constant `3`
(asymptotic `48 ε⁻⁴`) are optimal across all smooth trapped surfaces on `S²`.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

open scoped BigOperators

/-! ## Explicit Orthonormal Frame `(poleFrameE1 p, poleFrameE2 p, p)` and Cylindrical Map -/

/-- Euclidean cross product on `Vec3 = Fin 3 → ℝ`. -/
def cross3 (a b : Vec3) : Vec3 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
    | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

/-- Unit vector `e₁ ∈ p⊥` associated to any pole `p ∈ S²`. -/
noncomputable def poleFrameE1 (p : UnitSphere2) : Vec3 :=
  if (1 / 4 : ℝ) < p.1 0 ^ 2 + p.1 1 ^ 2 then
    let r := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
    fun i =>
      match i with
      | ⟨0, _⟩ => -p.1 1 / r
      | ⟨1, _⟩ => p.1 0 / r
      | ⟨2, _⟩ => 0
  else
    let r := Real.sqrt (p.1 1 ^ 2 + p.1 2 ^ 2)
    fun i =>
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => -p.1 2 / r
      | ⟨2, _⟩ => p.1 1 / r

/-- Second unit vector `e₂ = p × e₁` completing the right-handed orthonormal frame `(e₁, e₂, p)`. -/
noncomputable def poleFrameE2 (p : UnitSphere2) : Vec3 :=
  cross3 p.1 (poleFrameE1 p)

lemma poleFrame_orthonormal (p : UnitSphere2) :
    normSq3 (poleFrameE1 p) = 1 ∧
      dot3 p.1 (poleFrameE1 p) = 0 ∧
      normSq3 (poleFrameE2 p) = 1 ∧
      dot3 p.1 (poleFrameE2 p) = 0 ∧
      dot3 (poleFrameE1 p) (poleFrameE2 p) = 0 := by
  have hp := p.2
  simp only [normSq3, dot3] at hp
  have he1 : normSq3 (poleFrameE1 p) = 1 ∧ dot3 p.1 (poleFrameE1 p) = 0 := by
    unfold poleFrameE1
    by_cases h : (1 / 4 : ℝ) < p.1 0 ^ 2 + p.1 1 ^ 2
    · simp only [h, ite_true]
      set s := p.1 0 ^ 2 + p.1 1 ^ 2
      have hs_pos : 0 < s := lt_trans (by norm_num) h
      have hr_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
      have hrsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
      constructor
      · simp only [normSq3, dot3]
        field_simp [hr_ne]; nlinarith [hrsq]
      · simp only [dot3]
        field_simp [hr_ne]; ring
    · simp only [h, ite_false]
      set s := p.1 1 ^ 2 + p.1 2 ^ 2
      have hs_pos : 0 < s := by simp only [s]; nlinarith
      have hr_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
      have hrsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
      constructor
      · simp only [normSq3, dot3]
        field_simp [hr_ne]; nlinarith [hrsq]
      · simp only [dot3]
        field_simp [hr_ne]; ring
  refine ⟨he1.1, he1.2, ?_, ?_, ?_⟩
  · have h1 := he1.1
    have h2 := he1.2
    simp only [poleFrameE2, cross3, normSq3, dot3] at h1 h2 ⊢
    nlinarith
  · simp only [poleFrameE2, cross3, dot3]; ring
  · simp only [poleFrameE2, cross3, dot3]; ring

lemma poleFrame_outer_sum (p : UnitSphere2) (i j : Fin 3) :
    poleFrameE1 p i * poleFrameE1 p j +
      poleFrameE2 p i * poleFrameE2 p j +
      p.1 i * p.1 j = if i = j then 1 else 0 := by
  obtain ⟨he1, hpe1, -, -, -⟩ := poleFrame_orthonormal p
  have hp := p.2
  set p0 := p.1 0; set p1 := p.1 1; set p2 := p.1 2
  set e0 := poleFrameE1 p 0; set e1 := poleFrameE1 p 1; set e2 := poleFrameE1 p 2
  have hnp : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 - 1 = 0 := by
    simp only [normSq3, dot3] at hp; linarith
  have hne : e0 ^ 2 + e1 ^ 2 + e2 ^ 2 - 1 = 0 := by
    simp only [normSq3, dot3] at he1; linarith
  have hdpe : p0 * e0 + p1 * e1 + p2 * e2 = 0 := by
    simp only [dot3] at hpe1; exact hpe1
  fin_cases i <;> fin_cases j <;>
    simp only [poleFrameE2, cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       ↓reduceIte, Fin.reduceEq]
  · linear_combination (e1 ^ 2 + e2 ^ 2) * hnp + (1 - p0 ^ 2) * hne +
      (e0 * p0 - e1 * p1 - e2 * p2) * hdpe
  · linear_combination (-e0 * e1) * hnp + (-p0 * p1) * hne + (e0 * p1 + e1 * p0) * hdpe
  · linear_combination (-e0 * e2) * hnp + (-p0 * p2) * hne + (e0 * p2 + e2 * p0) * hdpe
  · linear_combination (-e0 * e1) * hnp + (-p0 * p1) * hne + (e0 * p1 + e1 * p0) * hdpe
  · linear_combination (e0 ^ 2 + e2 ^ 2) * hnp + (1 - p1 ^ 2) * hne +
      (-e0 * p0 + e1 * p1 - e2 * p2) * hdpe
  · linear_combination (-e1 * e2) * hnp + (-p1 * p2) * hne + (e1 * p2 + e2 * p1) * hdpe
  · linear_combination (-e0 * e2) * hnp + (-p0 * p2) * hne + (e0 * p2 + e2 * p0) * hdpe
  · linear_combination (-e1 * e2) * hnp + (-p1 * p2) * hne + (e1 * p2 + e2 * p1) * hdpe
  · linear_combination (1 - e2 ^ 2) * hnp + (p0 ^ 2 + p1 ^ 2) * hne +
      (-e0 * p0 - e1 * p1 + e2 * p2) * hdpe

/-- Radial unit vector `cos α e₁ + sin α e₂` in the equatorial plane `p⊥`. -/
noncomputable def cylEquatRad (p : UnitSphere2) (α : ℝ) : Vec3 :=
  fun i => Real.cos α * poleFrameE1 p i + Real.sin α * poleFrameE2 p i

/-- Tangential unit vector `-sin α e₁ + cos α e₂` in the equatorial plane `p⊥`. -/
noncomputable def cylEquatTan (p : UnitSphere2) (α : ℝ) : Vec3 :=
  fun i => -Real.sin α * poleFrameE1 p i + Real.cos α * poleFrameE2 p i

/-- Unclamped cylindrical parameterization `√(u(2 - u)) c_r(α) + (1 - u) p` on `[0, 2] × ℝ`. -/
noncomputable def cylRawVec (p : UnitSphere2) (u α : ℝ) : Vec3 :=
  fun i => Real.sqrt (u * (2 - u)) * cylEquatRad p α i + (1 - u) * p.1 i

/-- Unit meridian tangent `(1 - u) c_r(α) - √(u(2 - u)) p` along `S²`. -/
noncomputable def cylTauU (p : UnitSphere2) (u α : ℝ) : Vec3 :=
  fun i => (1 - u) * cylEquatRad p α i - Real.sqrt (u * (2 - u)) * p.1 i

lemma cylEquatRad_normSq_and_ortho (p : UnitSphere2) (α : ℝ) :
    normSq3 (cylEquatRad p α) = 1 ∧ dot3 p.1 (cylEquatRad p α) = 0 := by
  obtain ⟨he1, hpe1, he2, hpe2, he12⟩ := poleFrame_orthonormal p
  have htrig := Real.sin_sq_add_cos_sq α
  simp only [cylEquatRad, normSq3, dot3] at he1 hpe1 he2 hpe2 he12 ⊢
  constructor
  · linear_combination Real.cos α ^ 2 * he1 + Real.sin α ^ 2 * he2 +
      2 * Real.cos α * Real.sin α * he12 + htrig
  · linear_combination Real.cos α * hpe1 + Real.sin α * hpe2

lemma cylRawVec_normSq_eq_one (p : UnitSphere2) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (α : ℝ) :
    normSq3 (cylRawVec p u α) = 1 := by
  obtain ⟨hcr, hpcr⟩ := cylEquatRad_normSq_and_ortho p α
  have hp := p.2
  set s := Real.sqrt (u * (2 - u))
  have hsq : s ^ 2 = u * (2 - u) := Real.sq_sqrt (mul_nonneg hu0 (by linarith))
  simp only [cylRawVec, normSq3, dot3] at hp hcr hpcr ⊢
  linear_combination s ^ 2 * hcr + (1 - u) ^ 2 * hp + 2 * s * (1 - u) * hpcr + hsq

lemma cylFrame_outer_sum (p : UnitSphere2) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (α : ℝ)
    (i j : Fin 3) :
    cylRawVec p u α i * cylRawVec p u α j +
      cylTauU p u α i * cylTauU p u α j +
      cylEquatTan p α i * cylEquatTan p α j = if i = j then 1 else 0 := by
  have hsq : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) :=
    Real.sq_sqrt (mul_nonneg hu0 (by linarith))
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hbase := poleFrame_outer_sum p i j
  have hid1 :
      cylRawVec p u α i * cylRawVec p u α j + cylTauU p u α i * cylTauU p u α j =
        (Real.sqrt (u * (2 - u)) ^ 2 + (1 - u) ^ 2) *
          (cylEquatRad p α i * cylEquatRad p α j + p.1 i * p.1 j) := by
    simp only [cylRawVec, cylTauU]; ring
  rw [hid1, hsq, show u * (2 - u) + (1 - u) ^ 2 = 1 by ring, one_mul]
  have hid2 :
      cylEquatRad p α i * cylEquatRad p α j + p.1 i * p.1 j +
        cylEquatTan p α i * cylEquatTan p α j =
      (Real.cos α ^ 2 + Real.sin α ^ 2) *
        (poleFrameE1 p i * poleFrameE1 p j + poleFrameE2 p i * poleFrameE2 p j) +
        p.1 i * p.1 j := by
    simp only [cylEquatRad, cylEquatTan]; ring
  rw [hid2, htrig, one_mul, hbase]

/-- Globally defined continuous cylindrical parameterization `cylMap p : ℝ → ℝ → S²`
clamped outside `[0, 2]` so it takes plain real arguments `(u, α)` everywhere. -/
noncomputable def cylMap (p : UnitSphere2) (u α : ℝ) : UnitSphere2 :=
  let uc := max 0 (min 2 u)
  ⟨cylRawVec p uc α, cylRawVec_normSq_eq_one p (le_max_left 0 _)
    (max_le (by norm_num) (min_le_left 2 u)) α⟩

lemma cylMap_coe_of_mem (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 2) (α : ℝ) :
    (cylMap p u α).1 = cylRawVec p u α := by
  have hclamp : max 0 (min 2 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  simp [cylMap, hclamp]

lemma cylMap_two (p : UnitSphere2) (α : ℝ) : cylMap p 2 α = antipode2 p := by
  apply Subtype.ext
  rw [cylMap_coe_of_mem p ⟨by norm_num, le_rfl⟩ α]
  ext i
  simp [cylRawVec, antipode2]; ring

lemma cylMap_two_pi (p : UnitSphere2) (u : ℝ) : cylMap p u (2 * Real.pi) = cylMap p u 0 := by
  apply Subtype.ext
  ext i
  simp [cylMap, cylRawVec, cylEquatRad]

lemma dot3_pole_cylMap (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 2) (α : ℝ) :
    1 - dot3 p.1 (cylMap p u α).1 = u := by
  obtain ⟨-, hpcr⟩ := cylEquatRad_normSq_and_ortho p α
  have hp := p.2
  rw [cylMap_coe_of_mem p hu α]
  simp only [cylRawVec, normSq3, dot3] at hp hpcr ⊢
  linear_combination -(Real.sqrt (u * (2 - u))) * hpcr - (1 - u) * hp

lemma continuous_uncurry_cylMap (p : UnitSphere2) :
    Continuous (fun q : ℝ × ℝ => cylMap p q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  have huc : Continuous (fun q : ℝ × ℝ => max (0 : ℝ) (min 2 q.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hsqrt : Continuous (fun q : ℝ × ℝ =>
      Real.sqrt ((max (0 : ℝ) (min 2 q.1)) * (2 - max (0 : ℝ) (min 2 q.1)))) :=
    (huc.mul (continuous_const.sub huc)).sqrt
  have hrad : Continuous (fun q : ℝ × ℝ => cylEquatRad p q.2 i) :=
    (Real.continuous_cos.comp continuous_snd).mul continuous_const |>.add
      ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
  exact (hsqrt.mul hrad).add ((continuous_const.sub huc).mul continuous_const)

/-! ## Cylindrical Frame Decomposition of `|∇_{S²} R|²` and `Δ_{S²} R` -/

lemma vec3_eq_sum_single (v : Vec3) :
    v = ∑ i : Fin 3, (v i) • (Pi.single i (1 : ℝ) : Vec3) := by
  ext k
  fin_cases k <;> simp [Pi.single_apply]

lemma hasDerivAt_vec3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t) :
    HasDerivAt f f' t := by
  have hf_eq : f = fun s =>
      ((f s 0) • (Pi.single 0 (1 : ℝ) : Vec3) +
        (f s 1) • (Pi.single 1 (1 : ℝ) : Vec3)) +
        (f s 2) • (Pi.single 2 (1 : ℝ) : Vec3) := by
    funext s; conv_lhs => rw [vec3_eq_sum_single (f s), Fin.sum_univ_three]
  have hf'_eq : f' =
      ((f' 0) • (Pi.single 0 (1 : ℝ) : Vec3) +
        (f' 1) • (Pi.single 1 (1 : ℝ) : Vec3)) +
        (f' 2) • (Pi.single 2 (1 : ℝ) : Vec3) := by
    conv_lhs => rw [vec3_eq_sum_single f', Fin.sum_univ_three]
  rw [hf_eq, hf'_eq]
  exact (((h 0).smul_const _).add ((h 1).smul_const _)).add ((h 2).smul_const _)

lemma clm_vec3_apply_eq_sum (L : Vec3 →L[ℝ] ℝ) (v : Vec3) :
    L v = ∑ i : Fin 3, v i * L (Pi.single i 1) := by
  conv_lhs => rw [vec3_eq_sum_single v]
  simp [map_sum, map_smul, smul_eq_mul]

lemma clm2_vec3_apply_eq_sum (B : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) (v w : Vec3) :
    B v w = ∑ i : Fin 3, ∑ j : Fin 3, v i * w j * B (Pi.single i 1) (Pi.single j 1) := by
  rw [clm_vec3_apply_eq_sum (B v) w]
  conv_lhs =>
    arg 2; ext j
    rw [show (B v) (Pi.single j 1) =
      ∑ i : Fin 3, v i * B (Pi.single i 1) (Pi.single j 1) by
      conv_lhs => rw [vec3_eq_sum_single v]
      simp [map_sum, map_smul, smul_eq_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

lemma hasDerivAt_fderiv_vec3 {F : Vec3 → ℝ} {γ V : ℝ → Vec3} {γ' V' : Vec3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (γ t))
    (hγ : HasDerivAt γ γ' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s => fderiv ℝ F (γ s) (V s))
      (fderiv ℝ F (γ t) V' + fderiv ℝ (fderiv ℝ F) (γ t) γ' (V t)) t := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (γ t) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((hDF.hasFDerivAt.comp_hasDerivAt t hγ).clm_apply hV).congr_deriv (by abel)

lemma partialDeriv3_second_eq_fderiv2 {F : Vec3 → ℝ} {x : Vec3}
    (hF : ContDiffAt ℝ 2 F x) (i : Fin 3) :
    partialDeriv3 i (partialDeriv3 i F) x =
      fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1) := by
  have hdiff2 : DifferentiableAt ℝ (partialDeriv3 i F) x :=
    differentiableAt_partialDeriv3_of_contDiffAt i hF
  have hline1 := hasDerivAt_line_at i 0 (by simpa using hdiff2)
  simp only [zero_smul, add_zero] at hline1
  have hγ : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Vec3)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Vec3)).const_add x
  have hF0 : ContDiffAt ℝ 2 F (x + (0 : ℝ) • (Pi.single i 1 : Vec3)) := by simpa using hF
  have hline2 := hasDerivAt_fderiv_vec3 hF0 hγ (hasDerivAt_const (0 : ℝ) (Pi.single i 1))
  simp only [zero_smul, add_zero, map_zero, zero_add] at hline2
  exact hline1.unique hline2

lemma homogExt_ray_pos (f : UnitSphere2 → ℝ) (ω : UnitSphere2) {t : ℝ} (ht : 0 < t) :
    homogExt f (t • ω.1) = f ω := by
  have hnsq : normSq3 (t • ω.1) = t ^ 2 := by
    have h1 := ω.2
    simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    nlinarith
  have hne : t • ω.1 ≠ 0 := smul_ne_zero (ne_of_gt ht) (unit_coe_ne_zero ω)
  have hnorm : norm3 (t • ω.1) = t := by
    unfold norm3
    rw [hnsq, Real.sqrt_sq (le_of_lt ht)]
  have hproj : projSphere2 (t • ω.1) hne = ω := by
    apply Subtype.ext
    ext i
    simp [projSphere2, hnorm, ne_of_gt ht]
  simp [homogExt, hne, hproj]

lemma fderiv_homogExt_ray_pos {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (ω : UnitSphere2) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (homogExt R) (t • ω.1) ω.1 = 0 := by
  have hne : t • ω.1 ≠ 0 := smul_ne_zero (ne_of_gt ht) (unit_coe_ne_zero ω)
  have hd : DifferentiableAt ℝ (homogExt R) (t • ω.1) :=
    (contDiffAt_homogExt hR hne).differentiableAt (by norm_num)
  have hγ : HasDerivAt (fun s : ℝ => s • ω.1) ω.1 t := by
    simpa using (hasDerivAt_id t).smul_const ω.1
  have hcomp : HasDerivAt (fun s : ℝ => homogExt R (s • ω.1))
      (fderiv ℝ (homogExt R) (t • ω.1) ω.1) t :=
    show HasDerivAt ((homogExt R) ∘ (fun s : ℝ => s • ω.1)) _ t from
      hd.hasFDerivAt.comp_hasDerivAt t hγ
  have hev : (fun s : ℝ => homogExt R (s • ω.1)) =ᶠ[nhds t] (fun _ : ℝ => R ω) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact homogExt_ray_pos R ω hs
  exact hcomp.unique ((hasDerivAt_const t (R ω)).congr_of_eventuallyEq hev)

lemma fderiv_homogExt_radial {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) (ω : UnitSphere2) :
    fderiv ℝ (homogExt R) ω.1 ω.1 = 0 := by
  simpa using fderiv_homogExt_ray_pos hR ω zero_lt_one

lemma fderiv2_homogExt_radial {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) (ω : UnitSphere2) :
    fderiv ℝ (fderiv ℝ (homogExt R)) ω.1 ω.1 ω.1 = 0 := by
  have hγ1 : HasDerivAt (fun s : ℝ => s • ω.1) ω.1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ω.1
  have hF1 : ContDiffAt ℝ 2 (homogExt R) ((1 : ℝ) • ω.1) := by
    simpa using contDiffAt_homogExt hR (unit_coe_ne_zero ω)
  have hd2 := hasDerivAt_fderiv_vec3 hF1 hγ1 (hasDerivAt_const (1 : ℝ) ω.1)
  simp only [one_smul, map_zero, zero_add] at hd2
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds (1 : ℝ)]
      (fun s : ℝ => fderiv ℝ (homogExt R) (s • ω.1) ω.1) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact (fderiv_homogExt_ray_pos hR ω hs).symm
  exact (hd2.congr_of_eventuallyEq hev).unique (hasDerivAt_const (1 : ℝ) 0)

/-- Explicit `u`-derivative formula `(1 / √(u(2-u))) DF(Φ(u, α))(τ_u)` on `u ∈ (0, 2)`. -/
noncomputable def cylDerivU (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u α : ℝ) : ℝ :=
  (1 / Real.sqrt (u * (2 - u))) *
    fderiv ℝ (homogExt R) (cylMap p u α).1 (cylTauU p u α)

/-- Globally continuous meridian flux `√(u(2-u)) DF(Φ(u, α))(τ_u)` equal to
`u (2 - u) ∂_u(R(Φ(u, α)))` on `(0, 2)` and vanishing identically at `u = 0` and `u = 2`. -/
noncomputable def cylFluxU (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u α : ℝ) : ℝ :=
  Real.sqrt (u * (2 - u)) *
    fderiv ℝ (homogExt R) (cylMap p u α).1 (cylTauU p u α)

/-- Explicit `α`-derivative `√(u(2-u)) DF(Φ(u, α))(τ_α)`. -/
noncomputable def cylDerivAlpha (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u α : ℝ) : ℝ :=
  Real.sqrt (u * (2 - u)) *
    fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatTan p α)

/-- Explicit `u`-derivative of `cylFluxU` on `u ∈ (0, 2)`. -/
noncomputable def cylFluxUDeriv (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u α : ℝ) : ℝ :=
  (1 / Real.sqrt (u * (2 - u))) *
      fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α) +
    fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p u α).1 (cylTauU p u α) (cylTauU p u α)

/-- Explicit second `α`-derivative of `R(Φ(u, α))` on `u ∈ (0, 2)`. -/
noncomputable def cylDerivAlpha2 (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u α : ℝ) : ℝ :=
  -Real.sqrt (u * (2 - u)) *
      fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α) +
    u * (2 - u) *
      fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p u α).1 (cylEquatTan p α) (cylEquatTan p α)

lemma hasDerivAt_cylRawVec_u (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) (α : ℝ) :
    HasDerivAt (fun s => cylRawVec p s α)
      ((1 / Real.sqrt (u * (2 - u))) • cylTauU p u α) u := by
  have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
  have hsqrt_ne : Real.sqrt (u * (2 - u)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  have hd_quad : HasDerivAt (fun s : ℝ => s * (2 - s)) (2 - 2 * u) u := by
    exact ((hasDerivAt_id u).mul ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u))).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)
  have hd_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s * (2 - s)))
      ((1 - u) / Real.sqrt (u * (2 - u))) u :=
    (hd_quad.sqrt (ne_of_gt hu_pos)).congr_deriv (by ring)
  refine hasDerivAt_vec3 fun i => ?_
  have h1 := hd_sqrt.mul_const (cylEquatRad p α i)
  have h2 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const (p.1 i)
  refine (h1.add h2).congr_deriv ?_
  simp only [cylTauU, Pi.smul_apply, smul_eq_mul]
  field_simp [hsqrt_ne]; ring

lemma hasDerivAt_cylRawVec_alpha (p : UnitSphere2) (u α : ℝ) :
    HasDerivAt (fun β => cylRawVec p u β)
      (Real.sqrt (u * (2 - u)) • cylEquatTan p α) α := by
  refine hasDerivAt_vec3 fun i => ?_
  have hrad : HasDerivAt (fun β => cylEquatRad p β i) (cylEquatTan p α i) α := by
    unfold cylEquatRad cylEquatTan
    exact (((Real.hasDerivAt_cos α).mul_const _).add
      ((Real.hasDerivAt_sin α).mul_const _)).congr_deriv (by ring)
  exact ((hrad.const_mul (Real.sqrt (u * (2 - u)))).add
    (hasDerivAt_const α ((1 - u) * p.1 i))).congr_deriv (by simp [Pi.smul_apply])

lemma hasDerivAt_cylMap_u {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) (α : ℝ) :
    HasDerivAt (fun s => R (cylMap p s α)) (cylDerivU R p u α) u := by
  have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hev : (fun s => R (cylMap p s α)) =ᶠ[nhds u]
      fun s => homogExt R (cylRawVec p s α) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    have hsc : s ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [← homogExt_coe_unit R (cylMap p s α), cylMap_coe_of_mem p hsc α]
  have hx_eq : cylRawVec p u α = (cylMap p u α).1 := (cylMap_coe_of_mem p hu_cc α).symm
  have hdF : DifferentiableAt ℝ (homogExt R) (cylRawVec p u α) := by
    rw [hx_eq]
    exact (contDiffAt_homogExt hR (unit_coe_ne_zero _)).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun s => homogExt R (cylRawVec p s α))
      (fderiv ℝ (homogExt R) (cylRawVec p u α)
        ((1 / Real.sqrt (u * (2 - u))) • cylTauU p u α)) u :=
    show HasDerivAt ((homogExt R) ∘ (fun s => cylRawVec p s α)) _ u from
      hdF.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_cylRawVec_u p hu α)
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hx_eq, map_smul, smul_eq_mul]
  rfl

lemma hasDerivAt_cylFluxU {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) (α : ℝ) :
    HasDerivAt (fun s => cylFluxU R p s α) (cylFluxUDeriv R p u α) u := by
  have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
  have hsqrt_ne : Real.sqrt (u * (2 - u)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  set V : ℝ → Vec3 := fun s => Real.sqrt (s * (2 - s)) • cylTauU p s α
  have hev : (fun s => cylFluxU R p s α) =ᶠ[nhds u]
      fun s => fderiv ℝ (homogExt R) (cylRawVec p s α) (V s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    have hsc : s ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    unfold cylFluxU
    rw [cylMap_coe_of_mem p hsc α, map_smul, smul_eq_mul]
  have hd_quad : HasDerivAt (fun s : ℝ => s * (2 - s)) (2 - 2 * u) u := by
    exact ((hasDerivAt_id u).mul ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u))).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)
  have hd_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s * (2 - s)))
      ((1 - u) / Real.sqrt (u * (2 - u))) u :=
    (hd_quad.sqrt (ne_of_gt hu_pos)).congr_deriv (by ring)
  set V' : Vec3 := fun i =>
    ((1 - 4 * u + 2 * u ^ 2) / Real.sqrt (u * (2 - u))) * cylEquatRad p α i +
      (2 * u - 2) * p.1 i
  have hV : HasDerivAt V V' u := by
    refine hasDerivAt_vec3 fun i => ?_
    have hevV : (fun s => V s i) =ᶠ[nhds u] fun s =>
        (Real.sqrt (s * (2 - s)) * (1 - s)) * cylEquatRad p α i -
          (s * (2 - s)) * p.1 i := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      have hss : Real.sqrt (s * (2 - s)) * Real.sqrt (s * (2 - s)) = s * (2 - s) :=
        Real.mul_self_sqrt (le_of_lt (mul_pos hs.1 (by linarith [hs.2])))
      simp only [V, cylTauU, Pi.smul_apply, smul_eq_mul]
      linear_combination -(p.1 i) * hss
    have hd_prod := (hd_sqrt.mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).mul_const
      (cylEquatRad p α i)
    have hd_sub := hd_prod.sub (hd_quad.mul_const (p.1 i))
    refine (hd_sub.congr_of_eventuallyEq hevV).congr_deriv ?_
    have hsq : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) := Real.sq_sqrt (le_of_lt hu_pos)
    simp only [V', Pi.sub_apply, id_eq]
    field_simp [hsqrt_ne]; rw [hsq]; ring
  have hx_eq : cylRawVec p u α = (cylMap p u α).1 := (cylMap_coe_of_mem p hu_cc α).symm
  have hF2 : ContDiffAt ℝ 2 (homogExt R) (cylRawVec p u α) := by
    rw [hx_eq]; exact contDiffAt_homogExt hR (unit_coe_ne_zero _)
  have hd2 := hasDerivAt_fderiv_vec3 (γ := fun s => cylRawVec p s α) hF2
    (hasDerivAt_cylRawVec_u p hu α) hV
  refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
  have hV'_simple : V' = (1 / Real.sqrt (u * (2 - u))) • cylEquatRad p α -
      (2 : ℝ) • (cylMap p u α).1 := by
    rw [← hx_eq]
    ext i
    have hss : Real.sqrt (u * (2 - u)) * Real.sqrt (u * (2 - u)) = u * (2 - u) :=
      Real.mul_self_sqrt (le_of_lt hu_pos)
    simp only [V', cylRawVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsqrt_ne]
    linear_combination 2 * cylEquatRad p α i * hss
  rw [hx_eq, hV'_simple, map_sub, map_smul, map_smul,
    fderiv_homogExt_radial hR (cylMap p u α), smul_zero, sub_zero]
  simp only [V, cylFluxUDeriv, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hsqrt_ne]

lemma hasDerivAt_cylDerivAlpha {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 2) (α : ℝ) :
    HasDerivAt (fun β => cylDerivAlpha R p u β) (cylDerivAlpha2 R p u α) α := by
  set s := Real.sqrt (u * (2 - u))
  set V : ℝ → Vec3 := fun β => s • cylEquatTan p β
  have heq : (fun β => cylDerivAlpha R p u β) =
      fun β => fderiv ℝ (homogExt R) (cylRawVec p u β) (V β) := by
    funext β
    unfold cylDerivAlpha
    rw [cylMap_coe_of_mem p hu β, map_smul, smul_eq_mul]
  rw [heq]
  have hV : HasDerivAt V ((-s) • cylEquatRad p α) α := by
    refine hasDerivAt_vec3 fun i => ?_
    have htan : HasDerivAt (fun β => cylEquatTan p β i) (-cylEquatRad p α i) α := by
      unfold cylEquatTan cylEquatRad
      exact (((Real.hasDerivAt_sin α).neg.mul_const _).add
        ((Real.hasDerivAt_cos α).mul_const _)).congr_deriv (by ring)
    exact (htan.const_mul s).congr_deriv (by simp [Pi.smul_apply, smul_eq_mul])
  have hx_eq : cylRawVec p u α = (cylMap p u α).1 := (cylMap_coe_of_mem p hu α).symm
  have hF2 : ContDiffAt ℝ 2 (homogExt R) (cylRawVec p u α) := by
    rw [hx_eq]; exact contDiffAt_homogExt hR (unit_coe_ne_zero _)
  have hd2 := hasDerivAt_fderiv_vec3 hF2 (hasDerivAt_cylRawVec_alpha p u α) hV
  refine hd2.congr_deriv ?_
  have hs_sq : s * s = u * (2 - u) :=
    Real.mul_self_sqrt (mul_nonneg hu.1 (by linarith [hu.2]))
  rw [hx_eq]
  simp only [V, cylDerivAlpha2, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc s s, hs_sq]

/-- Pointwise cylindrical lower bound on `|∇_{S²} R|²` at `Φ(u, α)`:
`u (2 - u) (∂_u(R(Φ(u, α))))² ≤ |∇_{S²} R(Φ(u, α))|²`. -/
lemma sphereGradSq_cylMap_ge (R : UnitSphere2 → ℝ)
    (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) (α : ℝ) :
    u * (2 - u) * (cylDerivU R p u α) ^ 2 ≤ sphereGradSq R (cylMap p u α) := by
  have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
  have hsqrt_ne : Real.sqrt (u * (2 - u)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  have hsq : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) := Real.sq_sqrt (le_of_lt hu_pos)
  set L := fderiv ℝ (homogExt R) (cylMap p u α).1
  have hparseval :
      sphereGradSq R (cylMap p u α) =
        (L (cylRawVec p u α)) ^ 2 + (L (cylTauU p u α)) ^ 2 + (L (cylEquatTan p α)) ^ 2 := by
    rw [clm_vec3_apply_eq_sum L (cylRawVec p u α),
      clm_vec3_apply_eq_sum L (cylTauU p u α),
      clm_vec3_apply_eq_sum L (cylEquatTan p α)]
    unfold sphereGradSq sphereGradVec partialDeriv3
    have hf00 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 0
    have hf11 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 1 1
    have hf22 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 2 2
    have hf01 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 1
    have hf02 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 2
    have hf12 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 1 2
    simp only [Fin.reduceEq, ↓reduceIte] at hf00 hf11 hf22 hf01 hf02 hf12
    simp only [Fin.sum_univ_three, L]
    linear_combination
      -(L (Pi.single 0 1)) ^ 2 * hf00 -
      (L (Pi.single 1 1)) ^ 2 * hf11 -
      (L (Pi.single 2 1)) ^ 2 * hf22 -
      2 * (L (Pi.single 0 1)) * (L (Pi.single 1 1)) * hf01 -
      2 * (L (Pi.single 0 1)) * (L (Pi.single 2 1)) * hf02 -
      2 * (L (Pi.single 1 1)) * (L (Pi.single 2 1)) * hf12
  rw [hparseval]
  have hlhs : u * (2 - u) * (cylDerivU R p u α) ^ 2 = (L (cylTauU p u α)) ^ 2 := by
    unfold cylDerivU
    change u * (2 - u) * ((1 / Real.sqrt (u * (2 - u))) * L (cylTauU p u α)) ^ 2 = _
    field_simp [hsqrt_ne]; nlinarith [hsq]
  rw [hlhs]
  nlinarith [sq_nonneg (L (cylRawVec p u α)), sq_nonneg (L (cylEquatTan p α))]

/-- Pointwise cylindrical decomposition of `Δ_{S²} R` at `Φ(u, α)`:
`Δ_{S²} R(Φ(u, α)) = ∂_u(u(2 - u) ∂_u(R(Φ(u, α)))) + (1 / (u(2 - u))) ∂_α²(R(Φ(u, α)))`. -/
lemma sphereLaplacian_cylMap {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) (α : ℝ) :
    sphereLaplacian R (cylMap p u α) =
      cylFluxUDeriv R p u α + (1 / (u * (2 - u))) * cylDerivAlpha2 R p u α := by
  have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
  have hF2 : ContDiffAt ℝ 2 (homogExt R) (cylMap p u α).1 :=
    contDiffAt_homogExt hR (unit_coe_ne_zero _)
  set B := fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p u α).1
  have htrace :
      sphereLaplacian R (cylMap p u α) =
        B (cylRawVec p u α) (cylRawVec p u α) +
          B (cylTauU p u α) (cylTauU p u α) +
          B (cylEquatTan p α) (cylEquatTan p α) := by
    unfold sphereLaplacian
    have h0 := partialDeriv3_second_eq_fderiv2 hF2 0
    have h1 := partialDeriv3_second_eq_fderiv2 hF2 1
    have h2 := partialDeriv3_second_eq_fderiv2 hF2 2
    rw [clm2_vec3_apply_eq_sum B (cylRawVec p u α) (cylRawVec p u α),
      clm2_vec3_apply_eq_sum B (cylTauU p u α) (cylTauU p u α),
      clm2_vec3_apply_eq_sum B (cylEquatTan p α) (cylEquatTan p α)]
    have hf00 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 0
    have hf11 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 1 1
    have hf22 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 2 2
    have hf01 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 1
    have hf02 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 0 2
    have hf10 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 1 0
    have hf12 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 1 2
    have hf20 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 2 0
    have hf21 := cylFrame_outer_sum p hu_cc.1 hu_cc.2 α 2 1
    simp only [Fin.reduceEq, ↓reduceIte] at hf00 hf11 hf22 hf01 hf02 hf10 hf12 hf20 hf21
    simp only [Fin.sum_univ_three, h0, h1, h2, B]
    linear_combination
      -(B (Pi.single 0 1) (Pi.single 0 1)) * hf00 -
      (B (Pi.single 1 1) (Pi.single 1 1)) * hf11 -
      (B (Pi.single 2 1) (Pi.single 2 1)) * hf22 -
      (B (Pi.single 0 1) (Pi.single 1 1)) * hf01 -
      (B (Pi.single 0 1) (Pi.single 2 1)) * hf02 -
      (B (Pi.single 1 1) (Pi.single 0 1)) * hf10 -
      (B (Pi.single 1 1) (Pi.single 2 1)) * hf12 -
      (B (Pi.single 2 1) (Pi.single 0 1)) * hf20 -
      (B (Pi.single 2 1) (Pi.single 1 1)) * hf21
  rw [htrace]
  have hrad0 : B (cylRawVec p u α) (cylRawVec p u α) = 0 := by
    rw [← cylMap_coe_of_mem p hu_cc α]
    exact fderiv2_homogExt_radial hR (cylMap p u α)
  rw [hrad0, zero_add]
  unfold cylFluxUDeriv cylDerivAlpha2
  have hu1_ne : u ≠ 0 := ne_of_gt hu.1
  have hu2_ne : 2 - u ≠ 0 := by linarith [hu.2]
  have hsqrt_ne : Real.sqrt (u * (2 - u)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  have hss : Real.sqrt (u * (2 - u)) * Real.sqrt (u * (2 - u)) = u * (2 - u) :=
    Real.mul_self_sqrt (le_of_lt hu_pos)
  change B (cylTauU p u α) (cylTauU p u α) + B (cylEquatTan p α) (cylEquatTan p α) =
    (1 / Real.sqrt (u * (2 - u))) * fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α) +
      B (cylTauU p u α) (cylTauU p u α) +
      (1 / (u * (2 - u))) *
        (-Real.sqrt (u * (2 - u)) * fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α) +
          u * (2 - u) * B (cylEquatTan p α) (cylEquatTan p α))
  field_simp [hu1_ne, hu2_ne, hsqrt_ne]
  linear_combination (fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α)) * hss

/-! ## Azimuthal Averaging, Cauchy–Schwarz, and 1D Averaged KLR Inequality -/

lemma continuous_fderiv_homogExt {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) :
    Continuous (fun ω : UnitSphere2 => fderiv ℝ (homogExt R) ω.1) := by
  rw [continuous_iff_continuousAt]
  intro ω
  have hc : ContinuousAt (fderiv ℝ (homogExt R)) ω.1 :=
    ((contDiffAt_homogExt hR (unit_coe_ne_zero ω)).fderiv_right
      (m := 1) (by norm_num)).continuousAt
  exact hc.comp continuous_subtype_val.continuousAt

lemma continuous_fderiv2_homogExt {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) :
    Continuous (fun ω : UnitSphere2 => fderiv ℝ (fderiv ℝ (homogExt R)) ω.1) := by
  rw [continuous_iff_continuousAt]
  intro ω
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (homogExt R)) ω.1 :=
    (contDiffAt_homogExt hR (unit_coe_ne_zero ω)).fderiv_right (m := 1) (by norm_num)
  have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ (homogExt R))) ω.1 :=
    (hc1.fderiv_right (m := 0) le_rfl).continuousAt
  exact hc2.comp continuous_subtype_val.continuousAt

lemma continuous_uncurry_cylTauU (p : UnitSphere2) :
    Continuous (fun q : ℝ × ℝ => cylTauU p q.1 q.2) := by
  rw [continuous_pi_iff]
  intro i
  have hrad : Continuous (fun q : ℝ × ℝ => cylEquatRad p q.2 i) :=
    (Real.continuous_cos.comp continuous_snd).mul continuous_const |>.add
      ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
  have hsqrt : Continuous (fun q : ℝ × ℝ => Real.sqrt (q.1 * (2 - q.1))) :=
    (continuous_fst.mul (continuous_const.sub continuous_fst)).sqrt
  exact ((continuous_const.sub continuous_fst).mul hrad).sub (hsqrt.mul continuous_const)

lemma continuous_uncurry_cylEquatRad (p : UnitSphere2) :
    Continuous (fun q : ℝ × ℝ => cylEquatRad p q.2) := by
  rw [continuous_pi_iff]
  intro i
  exact ((Real.continuous_cos.comp continuous_snd).mul continuous_const).add
    ((Real.continuous_sin.comp continuous_snd).mul continuous_const)

lemma continuous_uncurry_cylEquatTan (p : UnitSphere2) :
    Continuous (fun q : ℝ × ℝ => cylEquatTan p q.2) := by
  rw [continuous_pi_iff]
  intro i
  exact (((Real.continuous_sin.comp continuous_snd).neg).mul continuous_const).add
    ((Real.continuous_cos.comp continuous_snd).mul continuous_const)

lemma continuous_uncurry_cylFluxU {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) :
    Continuous (Function.uncurry (cylFluxU R p)) := by
  have hsqrt : Continuous (fun q : ℝ × ℝ => Real.sqrt (q.1 * (2 - q.1))) :=
    (continuous_fst.mul (continuous_const.sub continuous_fst)).sqrt
  have hclm : Continuous (fun q : ℝ × ℝ => fderiv ℝ (homogExt R) (cylMap p q.1 q.2).1) :=
    (continuous_fderiv_homogExt hR).comp (continuous_uncurry_cylMap p)
  exact hsqrt.mul (hclm.clm_apply (continuous_uncurry_cylTauU p))

lemma continuousOn_uncurry_cylDerivU {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) :
    ContinuousOn (Function.uncurry (cylDerivU R p)) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ) := by
  have hsqrt : ContinuousOn (fun q : ℝ × ℝ => 1 / Real.sqrt (q.1 * (2 - q.1)))
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ) := by
    refine continuousOn_const.div
      ((continuous_fst.mul (continuous_const.sub continuous_fst)).sqrt.continuousOn) ?_
    intro q hq
    exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos hq.1.1 (by linarith [hq.1.2])))
  have hclm : Continuous (fun q : ℝ × ℝ =>
      fderiv ℝ (homogExt R) (cylMap p q.1 q.2).1 (cylTauU p q.1 q.2)) :=
    ((continuous_fderiv_homogExt hR).comp (continuous_uncurry_cylMap p)).clm_apply
      (continuous_uncurry_cylTauU p)
  exact hsqrt.mul hclm.continuousOn

lemma continuousOn_uncurry_cylFluxUDeriv {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R)
    (p : UnitSphere2) :
    ContinuousOn (Function.uncurry (cylFluxUDeriv R p)) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ) := by
  have hsqrt : ContinuousOn (fun q : ℝ × ℝ => 1 / Real.sqrt (q.1 * (2 - q.1)))
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ) := by
    refine continuousOn_const.div
      ((continuous_fst.mul (continuous_const.sub continuous_fst)).sqrt.continuousOn) ?_
    intro q hq
    exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos hq.1.1 (by linarith [hq.1.2])))
  have h1 : Continuous (fun q : ℝ × ℝ =>
      fderiv ℝ (homogExt R) (cylMap p q.1 q.2).1 (cylEquatRad p q.2)) :=
    ((continuous_fderiv_homogExt hR).comp (continuous_uncurry_cylMap p)).clm_apply
      (continuous_uncurry_cylEquatRad p)
  have h2 : Continuous (fun q : ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p q.1 q.2).1
        (cylTauU p q.1 q.2) (cylTauU p q.1 q.2)) :=
    (((continuous_fderiv2_homogExt hR).comp (continuous_uncurry_cylMap p)).clm_apply
      (continuous_uncurry_cylTauU p)).clm_apply (continuous_uncurry_cylTauU p)
  exact (hsqrt.mul h1.continuousOn).add h2.continuousOn

/-- Parametric Leibniz differentiation rule under `∫ α in 0..(2π)` on `(0, 2)`. -/
lemma hasDerivAt_integral_two_pi_on_Ioo {F F' : ℝ → ℝ → ℝ} {u₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 2)
    (hF_cont : ∀ u ∈ Set.Ioo (0 : ℝ) 2, Continuous (F u))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ))
    (hdiff : ∀ u ∈ Set.Ioo (0 : ℝ) 2, ∀ α : ℝ, HasDerivAt (fun s => F s α) (F' u α) u) :
    HasDerivAt (fun u => ∫ α in (0 : ℝ)..(2 * Real.pi), F u α)
      (∫ α in (0 : ℝ)..(2 * Real.pi), F' u₀ α) u₀ := by
  set u₁ : ℝ := u₀ / 2
  set u₂ : ℝ := (u₀ + 2) / 2
  have hu₁_pos : 0 < u₁ := by simp [u₁]; linarith [hu₀.1]
  have hu₂_lt2 : u₂ < 2 := by simp [u₂]; linarith [hu₀.2]
  have hu₁_lt : u₁ < u₀ := by simp [u₁]; linarith [hu₀.1]
  have hu₀_lt : u₀ < u₂ := by simp [u₂]; linarith [hu₀.2]
  have hsub : Set.Icc u₁ u₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun u hu =>
    ⟨lt_of_lt_of_le hu₁_pos hu.1, lt_of_le_of_lt hu.2 hu₂_lt2⟩
  have hrect_sub : Set.Icc u₁ u₂ ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi) ⊆
      Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ := fun q hq => ⟨hsub hq.1, trivial⟩
  rcases (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      (hF'_cont.mono hrect_sub) with ⟨C, hC⟩
  have hF'_u₀_cont : Continuous (F' u₀) := by
    have hcomp : Continuous (fun α : ℝ => (u₀, α)) := continuous_const.prodMk continuous_id
    exact hF'_cont.comp_continuous hcomp fun α => ⟨hu₀, trivial⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Icc u₁ u₂) (bound := fun _ => C)
    (Icc_mem_nhds hu₁_lt hu₀_lt)
    (by filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu
        exact (hF_cont u hu).aestronglyMeasurable)
    ((hF_cont u₀ hu₀).intervalIntegrable 0 (2 * Real.pi))
    hF'_u₀_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun α hα u hu =>
      hC (u, α) ⟨hu, Set.uIoc_subset_uIcc hα⟩)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun α _ u hu => hdiff u (hsub hu) α)).2

/-- Elementary Cauchy–Schwarz inequality for continuous integrands with `g > 0` on `[0, 2π]`. -/
lemma sq_integral_le_mul_div_integral {g g_u : ℝ → ℝ}
    (hg_cont : Continuous g) (hgu_cont : Continuous g_u)
    (hg_pos : ∀ α : ℝ, 0 < g α) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), g_u α) ^ 2 ≤
      (∫ α in (0 : ℝ)..(2 * Real.pi), (g_u α) ^ 2 / g α) *
        (∫ α in (0 : ℝ)..(2 * Real.pi), g α) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set A := ∫ α in (0 : ℝ)..(2 * Real.pi), (g_u α) ^ 2 / g α
  set B := ∫ α in (0 : ℝ)..(2 * Real.pi), g_u α
  set C := ∫ α in (0 : ℝ)..(2 * Real.pi), g α
  have hC_pos : 0 < C := by
    have hmin_ex := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr h2pi) hg_cont.continuousOn
    rcases hmin_ex with ⟨α₀, hα₀, hmin⟩
    have hm : 0 < g α₀ := hg_pos α₀
    have hint_ge := intervalIntegral.integral_mono_on h2pi
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hg_cont.intervalIntegrable 0 (2 * Real.pi))
      (fun α hα => hmin hα)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    have : 0 < 2 * Real.pi * g α₀ := mul_pos (by positivity) hm
    linarith
  set t : ℝ := B / C
  have hquad_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (g_u α - t * g α) ^ 2 / g α :=
    intervalIntegral.integral_nonneg h2pi fun α _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (hg_pos α))
  have hexpand : (fun α => (g_u α - t * g α) ^ 2 / g α) =
      fun α => ((g_u α) ^ 2 / g α - 2 * t * g_u α) + t ^ 2 * g α := by
    funext α
    have hne : g α ≠ 0 := ne_of_gt (hg_pos α)
    field_simp [hne]; ring
  have hint_A : IntervalIntegrable (fun α => (g_u α) ^ 2 / g α)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hgu_cont.pow 2).div hg_cont fun α => ne_of_gt (hg_pos α)).intervalIntegrable 0 (2 * Real.pi)
  have hint_B : IntervalIntegrable (fun α => 2 * t * g_u α)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hgu_cont).intervalIntegrable 0 (2 * Real.pi)
  have hint_C : IntervalIntegrable (fun α => t ^ 2 * g α)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hg_cont).intervalIntegrable 0 (2 * Real.pi)
  rw [hexpand, intervalIntegral.integral_add (hint_A.sub hint_B) hint_C,
    intervalIntegral.integral_sub hint_A hint_B,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hquad_nn
  change 0 ≤ (A - 2 * t * B) + t ^ 2 * C at hquad_nn
  have hmul := mul_le_mul_of_nonneg_right hquad_nn (le_of_lt hC_pos)
  have hid : ((A - 2 * t * B) + t ^ 2 * C) * C = A * C - B ^ 2 := by
    simp only [t]
    field_simp [ne_of_gt hC_pos]; ring
  rw [zero_mul, hid] at hmul
  linarith

/-- Azimuthal average `(2π)⁻¹ ∫_0^{2π} f(Φ(u, α)) dα`. -/
noncomputable def cylAvg (f : UnitSphere2 → ℝ) (p : UnitSphere2) (u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), f (cylMap p u α)

/-- Azimuthal average of the meridian flux `cylFluxU`. -/
noncomputable def cylFluxAvg (R : UnitSphere2 → ℝ) (p : UnitSphere2) (u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxU R p u α

lemma continuous_cylAvg {f : UnitSphere2 → ℝ} (hf : Continuous f) (p : UnitSphere2) :
    Continuous (cylAvg f p) := by
  unfold cylAvg
  have hunc : Continuous (Function.uncurry fun u α => f (cylMap p u α)) :=
    hf.comp (continuous_uncurry_cylMap p)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hunc continuous_const)

lemma continuous_cylFluxAvg {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) (p : UnitSphere2) :
    Continuous (cylFluxAvg R p) := by
  unfold cylFluxAvg
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (continuous_uncurry_cylFluxU hR p) continuous_const)

lemma cylAvg_two (f : UnitSphere2 → ℝ) (p : UnitSphere2) :
    cylAvg f p 2 = f (antipode2 p) := by
  unfold cylAvg
  simp only [cylMap_two, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [ne_of_gt Real.pi_pos]

lemma cylFluxAvg_zero (R : UnitSphere2 → ℝ) (p : UnitSphere2) :
    cylFluxAvg R p 0 = 0 := by
  unfold cylFluxAvg cylFluxU
  simp

lemma cylFluxAvg_two (R : UnitSphere2 → ℝ) (p : UnitSphere2) :
    cylFluxAvg R p 2 = 0 := by
  unfold cylFluxAvg cylFluxU
  simp

/-- **1D Azimuthally Averaged KLR Differential Inequality on `(0, 2)`**:
For any positive `R ∈ C²(S²)` solving `klrRadiusOp R (ω) < (1/2) M₀(ω)` (`M₀` continuous or bounded
above by an integrable/step profile; here we integrate `klrRadiusOp R` directly!), the azimuthal
average `r(u) = cylAvg R p u` and flux `q(u) = cylFluxAvg R p u` satisfy:
1. `HasDerivAt r (q u / (u (2 - u))) u` on `(0, 2)`,
2. `HasDerivAt q (q' u) u` on `(0, 2)` with `q'` continuous on `(0, 2)`, and
3. `-q'(u) + (q(u))² / (u (2 - u) r(u)) + r(u) ≤ cylAvg (klrRadiusOp R) p u` on `(0, 2)`. -/
lemma cylAvg_klr_subdifferential {R : UnitSphere2 → ℝ}
    (hR : IsC2OnSphere R) (hR_pos : ∀ ω, 0 < R ω) (p : UnitSphere2) :
    let r := cylAvg R p
    let q := cylFluxAvg R p
    let qp := fun u => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxUDeriv R p u α
    (∀ u : ℝ, 0 < r u) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt r (q u / (u * (2 - u))) u) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt q (qp u) u) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 2,
        -qp u + (q u) ^ 2 / (u * (2 - u) * r u) + r u ≤ cylAvg (klrRadiusOp R) p u) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h2pi_pos
  have hR_cont : Continuous R := hR.continuous
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    unfold cylAvg
    rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hR_cont.continuousOn with ⟨ω₀, -, hmin⟩
    have hm : 0 < R ω₀ := hR_pos ω₀
    have hg_u : Continuous (fun α : ℝ => R (cylMap p u α)) :=
      hR_cont.comp ((continuous_uncurry_cylMap p).comp
        ((continuous_const (y := u)).prodMk continuous_id))
    have hint_ge := intervalIntegral.integral_mono_on h2pi_nn
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hg_u.intervalIntegrable 0 (2 * Real.pi))
      fun α _ => hmin (Set.mem_univ _)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    have : 0 < 2 * Real.pi * R ω₀ := mul_pos h2pi_pos hm
    exact mul_pos (inv_pos.mpr h2pi_pos) (lt_of_lt_of_le this hint_ge)
  · intro u hu
    have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
    have hsqrt_pos : 0 < Real.sqrt (u * (2 - u)) := Real.sqrt_pos.mpr hu_pos
    have hd := hasDerivAt_integral_two_pi_on_Ioo (F := fun s α => R (cylMap p s α))
      (F' := cylDerivU R p) hu
      (fun s _ => hR_cont.comp ((continuous_uncurry_cylMap p).comp
        (continuous_const.prodMk continuous_id)))
      (continuousOn_uncurry_cylDerivU hR p)
      (fun s hs α => hasDerivAt_cylMap_u hR p hs α)
    refine (hd.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
    have heq_int : (∫ α in (0 : ℝ)..(2 * Real.pi), cylDerivU R p u α) =
        (1 / (u * (2 - u))) * ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxU R p u α := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext α
      unfold cylDerivU cylFluxU
      have hsq : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) := Real.sq_sqrt (le_of_lt hu_pos)
      field_simp [ne_of_gt hu.1, show 2 - u ≠ 0 by linarith [hu.2], ne_of_gt hsqrt_pos]
      rw [hsq]
    rw [heq_int]
    unfold cylFluxAvg
    ring
  · intro u hu
    have hd := hasDerivAt_integral_two_pi_on_Ioo (F := cylFluxU R p)
      (F' := cylFluxUDeriv R p) hu
      (fun s _ => (continuous_uncurry_cylFluxU hR p).comp
        (continuous_const.prodMk continuous_id))
      (continuousOn_uncurry_cylFluxUDeriv hR p)
      (fun s hs α => hasDerivAt_cylFluxU hR p hs α)
    exact hd.const_mul (2 * Real.pi)⁻¹
  · intro u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
    -- Periodic cancellation of `∫_0^{2π} cylDerivAlpha2 R p u α dα = 0`
    have halpha2_cont : Continuous (cylDerivAlpha2 R p u) := by
      unfold cylDerivAlpha2
      have h1 : Continuous (fun α : ℝ =>
          fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α)) :=
        (((continuous_fderiv_homogExt hR).comp ((continuous_uncurry_cylMap p).comp
          ((continuous_const (y := u)).prodMk continuous_id)))).clm_apply
          ((continuous_uncurry_cylEquatRad p).comp
            ((continuous_const (y := u)).prodMk continuous_id))
      have h2 : Continuous (fun α : ℝ =>
          fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p u α).1
            (cylEquatTan p α) (cylEquatTan p α)) :=
        ((((continuous_fderiv2_homogExt hR).comp ((continuous_uncurry_cylMap p).comp
          ((continuous_const (y := u)).prodMk continuous_id)))).clm_apply
          ((continuous_uncurry_cylEquatTan p).comp
            ((continuous_const (y := u)).prodMk continuous_id))).clm_apply
          ((continuous_uncurry_cylEquatTan p).comp
            ((continuous_const (y := u)).prodMk continuous_id))
      exact (continuous_const.mul h1).add (continuous_const.mul h2)
    have hperiodic : ∫ α in (0 : ℝ)..(2 * Real.pi), cylDerivAlpha2 R p u α = 0 := by
      have hderiv_eq : deriv (cylDerivAlpha R p u) = cylDerivAlpha2 R p u :=
        funext fun α => (hasDerivAt_cylDerivAlpha hR p hu_cc α).deriv
      rw [← hderiv_eq, intervalIntegral.integral_deriv_eq_sub
        (fun α _ => (hasDerivAt_cylDerivAlpha hR p hu_cc α).differentiableAt)
        (hderiv_eq ▸ halpha2_cont.intervalIntegrable 0 (2 * Real.pi))]
      have htan_per : cylEquatTan p (2 * Real.pi) = cylEquatTan p 0 := by
        ext i; simp [cylEquatTan]
      simp [cylDerivAlpha, cylMap_two_pi, htan_per]
    -- Continuity of pieces in `klrRadiusOp R (cylMap p u α)`
    have hg_cont : Continuous (fun α : ℝ => R (cylMap p u α)) :=
      hR_cont.comp ((continuous_uncurry_cylMap p).comp (continuous_const.prodMk continuous_id))
    have hgu_cont : Continuous (fun α : ℝ => cylDerivU R p u α) :=
      (continuousOn_uncurry_cylDerivU hR p).comp_continuous
        (continuous_const.prodMk continuous_id) fun α => ⟨hu, trivial⟩
    have hfluxd_cont : Continuous (fun α : ℝ => cylFluxUDeriv R p u α) :=
      (continuousOn_uncurry_cylFluxUDeriv hR p).comp_continuous
        (continuous_const.prodMk continuous_id) fun α => ⟨hu, trivial⟩
    have hlap_cont : Continuous (fun α : ℝ => sphereLaplacian R (cylMap p u α)) := by
      have heq : (fun α : ℝ => sphereLaplacian R (cylMap p u α)) =
          fun α => cylFluxUDeriv R p u α + (1 / (u * (2 - u))) * cylDerivAlpha2 R p u α :=
        funext fun α => sphereLaplacian_cylMap hR p hu α
      rw [heq]
      exact hfluxd_cont.add (continuous_const.mul halpha2_cont)
    have hgrad_cont : Continuous (fun α : ℝ => sphereGradSq R (cylMap p u α)) := by
      have hclm := (continuous_fderiv_homogExt hR).comp
        ((continuous_uncurry_cylMap p).comp ((continuous_const (y := u)).prodMk continuous_id))
      unfold sphereGradSq sphereGradVec partialDeriv3
      exact continuous_finsetSum _ fun i _ => (hclm.clm_apply continuous_const).pow 2
    -- Integrate `klrRadiusOp R (cylMap p u α)` over `[0, 2π]`
    have hcs := sq_integral_le_mul_div_integral hg_cont hgu_cont
      (fun α => hR_pos (cylMap p u α))
    have hflux_int : ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxU R p u α =
        u * (2 - u) * ∫ α in (0 : ℝ)..(2 * Real.pi), cylDerivU R p u α := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext α
      unfold cylFluxU cylDerivU
      have hsqrt_pos : 0 < Real.sqrt (u * (2 - u)) := Real.sqrt_pos.mpr hu_pos
      have hsq : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) := Real.sq_sqrt (le_of_lt hu_pos)
      field_simp [ne_of_gt hsqrt_pos]
      rw [hsq]
    have hlap_int : ∫ α in (0 : ℝ)..(2 * Real.pi), sphereLaplacian R (cylMap p u α) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxUDeriv R p u α := by
      have heq : (fun α : ℝ => sphereLaplacian R (cylMap p u α)) =
          fun α => cylFluxUDeriv R p u α + (1 / (u * (2 - u))) * cylDerivAlpha2 R p u α :=
        funext fun α => sphereLaplacian_cylMap hR p hu α
      rw [heq, intervalIntegral.integral_add
        (hfluxd_cont.intervalIntegrable 0 (2 * Real.pi))
        ((halpha2_cont.const_mul (1 / (u * (2 - u)))).intervalIntegrable 0 (2 * Real.pi)),
        intervalIntegral.integral_const_mul, hperiodic, mul_zero, add_zero]
    have hgrad_int :
        u * (2 - u) * (∫ α in (0 : ℝ)..(2 * Real.pi), (cylDerivU R p u α) ^ 2 / R (cylMap p u α)) ≤
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            sphereGradSq R (cylMap p u α) / R (cylMap p u α) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h2pi_nn
        ((continuous_const.mul ((hgu_cont.pow 2).div hg_cont
          fun α => ne_of_gt (hR_pos _))).intervalIntegrable 0 (2 * Real.pi))
        ((hgrad_cont.div hg_cont fun α => ne_of_gt (hR_pos _)).intervalIntegrable 0 (2 * Real.pi))
        fun α _ => ?_
      have hge := sphereGradSq_cylMap_ge R p hu α
      have hdiv := div_le_div_of_nonneg_right hge (le_of_lt (hR_pos (cylMap p u α)))
      rwa [mul_div_assoc] at hdiv
    have hklr_int :
        cylAvg (klrRadiusOp R) p u =
          -(2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxUDeriv R p u α) +
            (2 * Real.pi)⁻¹ *
              (∫ α in (0 : ℝ)..(2 * Real.pi),
                sphereGradSq R (cylMap p u α) / R (cylMap p u α)) +
            cylAvg R p u := by
      unfold cylAvg klrRadiusOp
      have hint1 : IntervalIntegrable (fun α => -sphereLaplacian R (cylMap p u α))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        hlap_cont.neg.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      have hint2 : IntervalIntegrable
          (fun α => sphereGradSq R (cylMap p u α) / R (cylMap p u α))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (hgrad_cont.div hg_cont fun α => ne_of_gt (hR_pos _)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      have hint3 : IntervalIntegrable (fun α => R (cylMap p u α))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      change (2 * Real.pi)⁻¹ *
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          ((-sphereLaplacian R (cylMap p u α)) +
            sphereGradSq R (cylMap p u α) / R (cylMap p u α)) + R (cylMap p u α)) = _
      rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_neg, hlap_int]
      ring
    rw [hklr_int]
    set I_R := ∫ α in (0 : ℝ)..(2 * Real.pi), R (cylMap p u α)
    set I_u := ∫ α in (0 : ℝ)..(2 * Real.pi), cylDerivU R p u α
    set I_q := ∫ α in (0 : ℝ)..(2 * Real.pi), (cylDerivU R p u α) ^ 2 / R (cylMap p u α)
    have hIR_pos : 0 < I_R := by
      rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hR_cont.continuousOn with ⟨ω₀, -, hmin⟩
      have hint_ge := intervalIntegral.integral_mono_on h2pi_nn
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hg_cont.intervalIntegrable 0 (2 * Real.pi))
        fun α _ => hmin (Set.mem_univ _)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      linarith [mul_pos h2pi_pos (hR_pos ω₀)]
    have hq_term :
        (cylFluxAvg R p u) ^ 2 / (u * (2 - u) * cylAvg R p u) =
          (2 * Real.pi)⁻¹ * (u * (2 - u) * (I_u ^ 2 / I_R)) := by
      unfold cylFluxAvg cylAvg
      rw [hflux_int]
      change ((2 * Real.pi)⁻¹ * (u * (2 - u) * I_u)) ^ 2 /
        (u * (2 - u) * ((2 * Real.pi)⁻¹ * I_R)) = _
      field_simp [ne_of_gt h2pi_pos, ne_of_gt hu_pos, ne_of_gt hIR_pos]
    have hcs_div : I_u ^ 2 / I_R ≤ I_q := (div_le_iff₀ hIR_pos).mpr hcs
    have hstep1 : (cylFluxAvg R p u) ^ 2 / (u * (2 - u) * cylAvg R p u) ≤
        (2 * Real.pi)⁻¹ * (u * (2 - u) * I_q) := by
      rw [hq_term]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcs_div (le_of_lt hu_pos)) (by positivity)
    have hstep2 : (2 * Real.pi)⁻¹ * (u * (2 - u) * I_q) ≤
        (2 * Real.pi)⁻¹ *
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            sphereGradSq R (cylMap p u α) / R (cylMap p u α)) :=
      mul_le_mul_of_nonneg_left hgrad_int (by positivity)
    dsimp only
    linarith

/-! ## 1D Pohozaev Multiplier and Headline Theorem 4 -/

/-- Strict Mean-Value-Theorem monotonicity: if `G` is continuous on `[a, b]` (`a < b`) and
`G' > 0` on `(a, b)`, then `G a < G b`. -/
lemma strict_lt_of_hasDerivAt_pos {G G' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt G (G' u) u)
    (hpos : ∀ u ∈ Set.Ioo a b, 0 < G' u) :
    G a < G b := by
  rcases exists_hasDerivAt_eq_slope G G' hab hcont hderiv with ⟨c, hc, hslope⟩
  have hpc : 0 < G' c := hpos c hc
  rw [hslope, lt_div_iff₀ (by linarith : 0 < b - a), zero_mul] at hpc
  linarith

/-- **1D Pohozaev Multiplier Inequality on `[0, 2]`**:
For continuous `ψ F : ℝ → ℝ` with `F 0 = 0`, `F 2 = 0`, `HasDerivAt ψ (F u / (u (2 - u))) u`,
and `HasDerivAt F (Fp u) u` on `(0, 2)` satisfying `Fp u + 1 < 0` on `(u_ε, 2)` and
`Fp u + 1 < (1/2) M_star e^{ψ(u)}` on `(0, 2)` (`0 < u_ε ≤ 1`, `M_star > 0`),
`6 (2 - u_ε) / (M_star u_ε²) < e^{ψ(2)}`. -/
lemma pohozaev_1d_liouville_lower_bound {ψ F Fp : ℝ → ℝ} {u_ε M_star : ℝ}
    (hψ_cont : Continuous ψ) (hF_cont : Continuous F)
    (hF0 : F 0 = 0) (hF2 : F 2 = 0)
    (huε_pos : 0 < u_ε) (huε_le1 : u_ε ≤ 1) (hM_pos : 0 < M_star)
    (hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt ψ (F u / (u * (2 - u))) u)
    (hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt F (Fp u) u)
    (hFp_out : ∀ u ∈ Set.Ioo u_ε 2, Fp u + 1 < 0)
    (hFp_all : ∀ u ∈ Set.Ioo (0 : ℝ) 2, Fp u + 1 < (1 / 2 : ℝ) * M_star * Real.exp (ψ u)) :
    6 * (2 - u_ε) / (M_star * u_ε ^ 2) < Real.exp (ψ 2) := by
  -- Step A1: On `[u_ε, 2)`, `2 - u < F u`
  have hF_gt_outer : ∀ u ∈ Set.Ico u_ε 2, 2 - u < F u := by
    intro u hu
    let G₁ : ℝ → ℝ := fun s => -(F s + s - 2)
    have hG₁_lt : G₁ u < G₁ 2 :=
      strict_lt_of_hasDerivAt_pos hu.2
        ((hF_cont.add continuous_id |>.sub continuous_const).neg.continuousOn)
        (fun s hs => (((hF_deriv s ⟨lt_of_lt_of_le huε_pos (le_trans hu.1 (le_of_lt hs.1)), hs.2⟩).add
          (hasDerivAt_id s)).sub (hasDerivAt_const s 2)).neg)
        (fun s hs => by
          have hlt := hFp_out s ⟨lt_of_le_of_lt hu.1 hs.1, hs.2⟩
          linarith)
    simp only [G₁, hF2] at hG₁_lt
    linarith
  have hF_uε : 2 - u_ε < F u_ε := hF_gt_outer u_ε ⟨le_rfl, by linarith⟩
  -- Step A2: Integrating `ψ' > 1 / u` on `[u_ε, 2]` gives `(2 / u_ε) e^{ψ(u_ε)} < e^{ψ(2)}`
  have hexp_outer : (2 / u_ε) * Real.exp (ψ u_ε) < Real.exp (ψ 2) := by
    let G₂ : ℝ → ℝ := fun s => ψ s - Real.log s
    have hlog_cont : ContinuousOn Real.log (Set.Icc u_ε 2) :=
      Real.continuousOn_log.mono fun s hs => ne_of_gt (lt_of_lt_of_le huε_pos hs.1)
    have hG₂_lt : G₂ u_ε < G₂ 2 :=
      strict_lt_of_hasDerivAt_pos (by linarith : u_ε < 2)
        (hψ_cont.continuousOn.sub hlog_cont)
        (fun s hs =>
          (hψ_deriv s ⟨lt_trans huε_pos hs.1, hs.2⟩).sub
            (Real.hasDerivAt_log (ne_of_gt (lt_trans huε_pos hs.1))))
        (fun s hs => by
          have hs_pos : 0 < s := lt_trans huε_pos hs.1
          have h2s_pos : 0 < 2 - s := by linarith [hs.2]
          have hFs : 2 - s < F s := hF_gt_outer s ⟨le_of_lt hs.1, hs.2⟩
          have hdiff : F s / (s * (2 - s)) - s⁻¹ = (F s - (2 - s)) / (s * (2 - s)) := by
            field_simp [ne_of_gt hs_pos, ne_of_gt h2s_pos]
          rw [hdiff]
          exact div_pos (by linarith) (mul_pos hs_pos h2s_pos))
    simp only [G₂] at hG₂_lt
    have hlog_div : Real.log (2 / u_ε) < ψ 2 - ψ u_ε := by
      rw [Real.log_div two_ne_zero (ne_of_gt huε_pos)]
      linarith
    have hexp_lt := Real.exp_lt_exp.mpr hlog_div
    rw [Real.exp_log (div_pos two_pos huε_pos), Real.exp_sub] at hexp_lt
    exact (lt_div_iff₀ (Real.exp_pos (ψ u_ε))).mp hexp_lt
  -- Step B: Locate last zero `u_* = sSup { u ∈ [0, u_ε] | F u ≤ 0 }`
  set Z : Set ℝ := { u ∈ Set.Icc 0 u_ε | F u ≤ 0 }
  have hZ_nonempty : Z.Nonempty := ⟨0, ⟨le_rfl, le_of_lt huε_pos⟩, le_of_eq hF0⟩
  have hZ_bdd : BddAbove Z := ⟨u_ε, fun _ hu => hu.1.2⟩
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_le hF_cont continuous_const)
  set u_star : ℝ := sSup Z
  have hu_star_mem : u_star ∈ Z := hZ_closed.csSup_mem hZ_nonempty hZ_bdd
  have hu_star_ge0 : 0 ≤ u_star := hu_star_mem.1.1
  have hu_star_lt : u_star < u_ε := by
    rcases eq_or_lt_of_le hu_star_mem.1.2 with heq | hlt
    · exfalso
      have : F u_ε ≤ 0 := heq ▸ hu_star_mem.2
      linarith
    · exact hlt
  have hF_pos_after : ∀ u ∈ Set.Ioc u_star u_ε, 0 < F u := by
    intro u hu
    by_contra hnot
    have hmem : u ∈ Z := ⟨⟨le_trans hu_star_ge0 (le_of_lt hu.1), hu.2⟩, le_of_not_gt hnot⟩
    exact not_le.mpr hu.1 (le_csSup hZ_bdd hmem)
  have hF_ustar_zero : F u_star = 0 := by
    refine le_antisymm hu_star_mem.2 ?_
    by_contra hneg
    have hlt0 : F u_star < 0 := lt_of_not_ge hneg
    have hev : ∀ᶠ u in nhds u_star, F u < 0 := hF_cont.continuousAt.eventually (gt_mem_nhds hlt0)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    set u_test : ℝ := min u_ε (u_star + δ / 2)
    have hgt : u_star < u_test := lt_min hu_star_lt (by linarith)
    have hle : u_test ≤ u_ε := min_le_left _ _
    have hdist : dist u_test u_star < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < u_test - u_star)]
      have : u_test ≤ u_star + δ / 2 := min_le_right _ _
      linarith
    have : 0 < F u_test := hF_pos_after u_test ⟨hgt, hle⟩
    linarith [hball hdist]
  -- Apply MVT to `G₃(u) = M_star u (2 - u) e^{ψ(u)} - ((F(u) + 2 - 2 u)² + 6 u (2 - u))` on `[u_*, u_ε]`
  let G₃ : ℝ → ℝ := fun s =>
    M_star * (s * (2 - s)) * Real.exp (ψ s) - ((F s + 2 - 2 * s) ^ 2 + 6 * (s * (2 - s)))
  have hG₃_cont : Continuous G₃ := by
    have hq1 : Continuous (fun s : ℝ => s * (2 - s)) :=
      continuous_id.mul (continuous_const.sub continuous_id)
    exact ((continuous_const.mul hq1).mul (Real.continuous_exp.comp hψ_cont)).sub
      (((hF_cont.add continuous_const |>.sub (continuous_const.mul continuous_id)).pow 2).add
        (continuous_const.mul hq1))
  have hG₃_lt : G₃ u_star < G₃ u_ε := by
    refine strict_lt_of_hasDerivAt_pos
      (G' := fun s => M_star * (F s + 2 - 2 * s) * Real.exp (ψ s) -
        (2 * (F s + 2 - 2 * s) * (Fp s - 2) + 6 * (2 - 2 * s)))
      hu_star_lt hG₃_cont.continuousOn (fun s hs => ?_) (fun s hs => ?_)
    · have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 2 :=
        ⟨lt_of_le_of_lt hu_star_ge0 hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩
      have hd_quad : HasDerivAt (fun t : ℝ => t * (2 - t)) (2 - 2 * s) s :=
        ((hasDerivAt_id s).mul ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s))).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (ψ t))
          (Real.exp (ψ s) * (F s / (s * (2 - s)))) s := by
        simpa [mul_comm] using (hψ_deriv s hs_ioo).exp
      have hd_term1 : HasDerivAt (fun t : ℝ => M_star * (t * (2 - t)) * Real.exp (ψ t))
          (M_star * (F s + 2 - 2 * s) * Real.exp (ψ s)) s :=
        (((hd_quad.const_mul M_star).mul hd_exp)).congr_deriv
          (by field_simp [ne_of_gt hs_ioo.1, show 2 - s ≠ 0 by linarith [hs_ioo.2]]; ring)
      have hd_lin : HasDerivAt (fun t : ℝ => F t + 2 - 2 * t) (Fp s - 2) s :=
        (((hF_deriv s hs_ioo).add (hasDerivAt_const s 2)).sub
          ((hasDerivAt_id s).const_mul 2)).congr_deriv (by simp)
      have hd_sq : HasDerivAt (fun t : ℝ => (F t + 2 - 2 * t) ^ 2)
          (2 * (F s + 2 - 2 * s) * (Fp s - 2)) s := by
        have hmul := (hd_lin.mul hd_lin).congr_deriv
          (show (Fp s - 2) * (F s + 2 - 2 * s) + (F s + 2 - 2 * s) * (Fp s - 2) =
            2 * (F s + 2 - 2 * s) * (Fp s - 2) by ring)
        exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => sq (F t + 2 - 2 * t))
      exact (hd_term1.sub (hd_sq.add (hd_quad.const_mul 6))).congr_deriv (by ring)
    · have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 2 :=
        ⟨lt_of_le_of_lt hu_star_ge0 hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩
      have hFs_pos : 0 < F s := hF_pos_after s ⟨hs.1, le_of_lt hs.2⟩
      have h2s_nn : 0 ≤ 2 - 2 * s := by linarith [hs.2]
      have hW_pos : 0 < F s + 2 - 2 * s := by linarith
      have hFp_lt := hFp_all s hs_ioo
      have hid : M_star * (F s + 2 - 2 * s) * Real.exp (ψ s) -
          (2 * (F s + 2 - 2 * s) * (Fp s - 2) + 6 * (2 - 2 * s)) =
          2 * (F s + 2 - 2 * s) * ((1 / 2 : ℝ) * M_star * Real.exp (ψ s) - (Fp s + 1)) +
            6 * F s := by ring
      -- match exact derivative expression from `ring_nf`
      have hpos_rhs : 0 < 2 * (F s + 2 - 2 * s) *
          ((1 / 2 : ℝ) * M_star * Real.exp (ψ s) - (Fp s + 1)) + 6 * F s := by
        have : 0 < (1 / 2 : ℝ) * M_star * Real.exp (ψ s) - (Fp s + 1) := by linarith
        positivity
      linarith
  -- Lower bound `G₃ u_* ≥ -4` in both cases `u_* = 0` and `0 < u_*`
  have hG₃_ustar : -4 ≤ G₃ u_star := by
    rcases eq_or_lt_of_le hu_star_ge0 with heq0 | hpos_ustar
    · rw [← heq0]
      simp only [G₃, hF0]
      norm_num
    · have hustar_ioo : u_star ∈ Set.Ioo (0 : ℝ) 2 :=
        ⟨hpos_ustar, lt_trans hu_star_lt (by linarith)⟩
      have hFp_nn : 0 ≤ Fp u_star := by
        by_contra hneg
        have hlt0 : Fp u_star < 0 := lt_of_not_ge hneg
        have hslope := (hF_deriv u_star hustar_ioo).tendsto_slope_zero_right
        have hev := hslope.eventually (gt_mem_nhds hlt0)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
        set t : ℝ := min (u_ε - u_star) (δ / 2)
        have ht_pos : 0 < t := lt_min (by linarith) (half_pos hδ)
        have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
          refine ⟨?_, ht_pos⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
        have hsl := hball ht_mem
        change t⁻¹ • (F (u_star + t) - F u_star) < 0 at hsl
        simp only [hF_ustar_zero, sub_zero, smul_eq_mul] at hsl
        have hFt_pos : 0 < F (u_star + t) :=
          hF_pos_after (u_star + t) ⟨by linarith, by
            have : t ≤ u_ε - u_star := min_le_left _ _
            linarith⟩
        have : 0 < t⁻¹ * F (u_star + t) := mul_pos (inv_pos.mpr ht_pos) hFt_pos
        linarith
      have hMexp_gt2 : 2 < M_star * Real.exp (ψ u_star) := by
        have := hFp_all u_star hustar_ioo
        linarith
      have hquad_pos : 0 < u_star * (2 - u_star) :=
        mul_pos hpos_ustar (by linarith)
      have hmul : 2 * (u_star * (2 - u_star)) <
          M_star * (u_star * (2 - u_star)) * Real.exp (ψ u_star) := by
        nlinarith
      simp only [G₃, hF_ustar_zero]
      nlinarith
  have hG₃_uε : -4 < G₃ u_ε := lt_of_le_of_lt hG₃_ustar hG₃_lt
  simp only [G₃] at hG₃_uε
  have hF_sq : ((2 - u_ε) + 2 - 2 * u_ε) ^ 2 < (F u_ε + 2 - 2 * u_ε) ^ 2 := by
    have : 0 < (2 - u_ε) + 2 - 2 * u_ε := by linarith
    nlinarith
  have halg : ((2 - u_ε) + 2 - 2 * u_ε) ^ 2 + 6 * (u_ε * (2 - u_ε)) - 4 =
      3 * (2 - u_ε) ^ 2 := by ring
  have hcore : 3 * (2 - u_ε) ^ 2 < M_star * (u_ε * (2 - u_ε)) * Real.exp (ψ u_ε) := by
    linarith
  have h2uε_pos : 0 < 2 - u_ε := by linarith
  have hexp_uε : 3 * (2 - u_ε) / (M_star * u_ε) < Real.exp (ψ u_ε) := by
    rw [div_lt_iff₀ (mul_pos hM_pos huε_pos)]
    have hdiv := (div_lt_div_iff_of_pos_right h2uε_pos).mpr hcore
    have hl : 3 * (2 - u_ε) ^ 2 / (2 - u_ε) = 3 * (2 - u_ε) := by
      field_simp [ne_of_gt h2uε_pos]
    have hr : M_star * (u_ε * (2 - u_ε)) * Real.exp (ψ u_ε) / (2 - u_ε) =
        Real.exp (ψ u_ε) * (M_star * u_ε) := by
      field_simp [ne_of_gt h2uε_pos]
    linarith
  calc 6 * (2 - u_ε) / (M_star * u_ε ^ 2)
      = (2 / u_ε) * (3 * (2 - u_ε) / (M_star * u_ε)) := by
        field_simp [ne_of_gt huε_pos, ne_of_gt hM_pos]; ring
    _ < (2 / u_ε) * Real.exp (ψ u_ε) :=
        mul_lt_mul_of_pos_left hexp_uε (div_pos two_pos huε_pos)
    _ < Real.exp (ψ 2) := hexp_outer

/-- **Headline Theorem 4 (Universal Non-Axisymmetric Single-Cap Trapped-Radius Upper Bound)**:
For **every** (not necessarily axisymmetric) positive profile `R ∈ C²(S²)` solving the KLR
trapped-surface inequality `klrRadiusOp R (ω) < (1 / 2) M₀(ω)` on `(S², γ₀)` with `M₀ ≤ M_star` on
`S²` and `M₀ ≤ 0` outside the closed geodesic cap `B̄_p(ε)` (`ε ∈ (0, π/2]`, `M_star > 0`),
`R(-p) < M_star sin⁴(ε/2) / (3 cos²(ε/2))`. -/
theorem universal_single_cap_radius_upper_bound
    (p : UnitSphere2) {ε M_star : ℝ} {M₀ R : UnitSphere2 → ℝ}
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) (hM_pos : 0 < M_star)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_supp : ∀ ω, ¬ inClosedGeodesicCap p ε ω → M₀ ω ≤ 0)
    (hR_c2 : IsC2OnSphere R) (hR_pos : ∀ ω, 0 < R ω)
    (hR_klr : ∀ ω, klrRadiusOp R ω < (1 / 2 : ℝ) * M₀ ω) :
    R (antipode2 p) < M_star * Real.sin (ε / 2) ^ 4 / (3 * Real.cos (ε / 2) ^ 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h2pi_pos
  have hsin : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (ε / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let u_ε : ℝ := 2 * Real.sin (ε / 2) ^ 2
  have huε_pos : 0 < u_ε := by positivity
  have huε_le1 : u_ε ≤ 1 := by
    change 2 * Real.sin (ε / 2) ^ 2 ≤ 1
    rw [← one_sub_cos_eq_two_sin_half_sq]
    have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε_pi⟩
    linarith
  obtain ⟨hr_pos, hr_deriv, hq_deriv, hklr_sub⟩ := cylAvg_klr_subdifferential hR_c2 hR_pos p
  set r := cylAvg R p
  set q := cylFluxAvg R p
  set qp := fun u => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), cylFluxUDeriv R p u α
  have hr_cont : Continuous r := continuous_cylAvg hR_c2.continuous p
  have hq_cont : Continuous q := continuous_cylFluxAvg hR_c2 p
  let ψ : ℝ → ℝ := fun u => -Real.log (r u)
  let F : ℝ → ℝ := fun u => -q u / r u
  let Fp : ℝ → ℝ := fun u => (-qp u * r u + q u * (q u / (u * (2 - u)))) / (r u) ^ 2
  have hψ_cont : Continuous ψ := (hr_cont.log fun u => ne_of_gt (hr_pos u)).neg
  have hF_cont : Continuous F := hq_cont.neg.div hr_cont fun u => ne_of_gt (hr_pos u)
  have hF0 : F 0 = 0 := by simp [F, q, cylFluxAvg_zero]
  have hF2 : F 2 = 0 := by simp [F, q, cylFluxAvg_two]
  have hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt ψ (F u / (u * (2 - u))) u := by
    intro u hu
    have hu_ne : u * (2 - u) ≠ 0 := ne_of_gt (mul_pos hu.1 (by linarith [hu.2]))
    have hru_ne : r u ≠ 0 := ne_of_gt (hr_pos u)
    refine (((hr_deriv u hu).log hru_ne).neg).congr_deriv ?_
    simp only [F]
    field_simp [hu_ne, hru_ne]
  have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt F (Fp u) u := by
    intro u hu
    exact (((hq_deriv u hu).neg).div (hr_deriv u hu) (ne_of_gt (hr_pos u))).congr_deriv
      (by simp only [Fp, Pi.neg_apply]; ring)
  -- Continuity of `α ↦ klrRadiusOp R (cylMap p u α)` for maximum-on-`[0, 2π]` strict bounds
  have hklr_alpha_cont : ∀ u ∈ Set.Ioo (0 : ℝ) 2,
      Continuous (fun α : ℝ => klrRadiusOp R (cylMap p u α)) := by
    intro u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hg_c : Continuous (fun α : ℝ => R (cylMap p u α)) :=
      hR_c2.continuous.comp ((continuous_uncurry_cylMap p).comp
        (continuous_const.prodMk continuous_id))
    have hfluxd_c : Continuous (fun α : ℝ => cylFluxUDeriv R p u α) :=
      (continuousOn_uncurry_cylFluxUDeriv hR_c2 p).comp_continuous
        (continuous_const.prodMk continuous_id) fun α => ⟨hu, trivial⟩
    have halpha2_c : Continuous (cylDerivAlpha2 R p u) := by
      unfold cylDerivAlpha2
      have h1 : Continuous (fun α : ℝ =>
          fderiv ℝ (homogExt R) (cylMap p u α).1 (cylEquatRad p α)) :=
        (((continuous_fderiv_homogExt hR_c2).comp ((continuous_uncurry_cylMap p).comp
          ((continuous_const (y := u)).prodMk continuous_id)))).clm_apply
          ((continuous_uncurry_cylEquatRad p).comp
            ((continuous_const (y := u)).prodMk continuous_id))
      have h2 : Continuous (fun α : ℝ =>
          fderiv ℝ (fderiv ℝ (homogExt R)) (cylMap p u α).1
            (cylEquatTan p α) (cylEquatTan p α)) :=
        ((((continuous_fderiv2_homogExt hR_c2).comp ((continuous_uncurry_cylMap p).comp
          ((continuous_const (y := u)).prodMk continuous_id)))).clm_apply
          ((continuous_uncurry_cylEquatTan p).comp
            ((continuous_const (y := u)).prodMk continuous_id))).clm_apply
          ((continuous_uncurry_cylEquatTan p).comp
            ((continuous_const (y := u)).prodMk continuous_id))
      exact (continuous_const.mul h1).add (continuous_const.mul h2)
    have hlap_c : Continuous (fun α : ℝ => sphereLaplacian R (cylMap p u α)) := by
      have heq : (fun α : ℝ => sphereLaplacian R (cylMap p u α)) =
          fun α => cylFluxUDeriv R p u α + (1 / (u * (2 - u))) * cylDerivAlpha2 R p u α :=
        funext fun α => sphereLaplacian_cylMap hR_c2 p hu α
      rw [heq]; exact hfluxd_c.add (continuous_const.mul halpha2_c)
    have hgrad_c : Continuous (fun α : ℝ => sphereGradSq R (cylMap p u α)) := by
      have hclm := (continuous_fderiv_homogExt hR_c2).comp
        ((continuous_uncurry_cylMap p).comp ((continuous_const (y := u)).prodMk continuous_id))
      unfold sphereGradSq sphereGradVec partialDeriv3
      exact continuous_finsetSum _ fun i _ => (hclm.clm_apply continuous_const).pow 2
    unfold klrRadiusOp
    exact (hlap_c.neg.add (hgrad_c.div hg_c fun α => ne_of_gt (hR_pos _))).add hg_c
  have hFp_id : ∀ u ∈ Set.Ioo (0 : ℝ) 2,
      Fp u + 1 ≤ cylAvg (klrRadiusOp R) p u * Real.exp (ψ u) := by
    intro u hu
    have hru_pos : 0 < r u := hr_pos u
    have hu_pos : 0 < u * (2 - u) := mul_pos hu.1 (by linarith [hu.2])
    have hexp : Real.exp (ψ u) = 1 / r u := by
      simp only [ψ, Real.exp_neg, Real.exp_log hru_pos, one_div]
    rw [hexp]
    have halg : Fp u + 1 = (-qp u + (q u) ^ 2 / (u * (2 - u) * r u) + r u) / r u := by
      simp only [Fp]
      field_simp [ne_of_gt hru_pos, ne_of_gt hu_pos]
    rw [halg, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hklr_sub u hu) (le_of_lt hru_pos)
  have hFp_out : ∀ u ∈ Set.Ioo u_ε 2, Fp u + 1 < 0 := by
    intro u hu
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_trans huε_pos hu.1, hu.2⟩
    have hc := hklr_alpha_cont u hu_ioo
    rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h2pi_nn) hc.continuousOn with
      ⟨α₀, -, hmax⟩
    have hnot_cap : ¬ inClosedGeodesicCap p ε (cylMap p u α₀) := by
      rw [inClosedGeodesicCap_iff_height_le (le_of_lt hε0) (by linarith [Real.pi_pos]),
        one_sub_cos_eq_two_sin_half_sq,
        dot3_pole_cylMap p ⟨le_of_lt hu_ioo.1, le_of_lt hu_ioo.2⟩ α₀]
      exact not_le.mpr hu.1
    have hlt0 : klrRadiusOp R (cylMap p u α₀) < 0 := by
      linarith [hR_klr (cylMap p u α₀), hM_supp (cylMap p u α₀) hnot_cap]
    have hint_le := intervalIntegral.integral_mono_on h2pi_nn
      (hc.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun α hα => hmax hα
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have havg_lt0 : cylAvg (klrRadiusOp R) p u < 0 := by
      unfold cylAvg
      have : ∫ α in (0 : ℝ)..(2 * Real.pi), klrRadiusOp R (cylMap p u α) < 0 := by
        nlinarith
      exact mul_neg_of_pos_of_neg (inv_pos.mpr h2pi_pos) this
    exact lt_of_le_of_lt (hFp_id u hu_ioo)
      (mul_neg_of_neg_of_pos havg_lt0 (Real.exp_pos _))
  have hFp_all : ∀ u ∈ Set.Ioo (0 : ℝ) 2,
      Fp u + 1 < (1 / 2 : ℝ) * M_star * Real.exp (ψ u) := by
    intro u hu
    have hc := hklr_alpha_cont u hu
    rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h2pi_nn) hc.continuousOn with
      ⟨α₀, -, hmax⟩
    have hltM : klrRadiusOp R (cylMap p u α₀) < (1 / 2 : ℝ) * M_star := by
      linarith [hR_klr (cylMap p u α₀), hM_upper (cylMap p u α₀)]
    have hint_le := intervalIntegral.integral_mono_on h2pi_nn
      (hc.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun α hα => hmax hα
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have havg_ltM : cylAvg (klrRadiusOp R) p u < (1 / 2 : ℝ) * M_star := by
      unfold cylAvg
      have h1 : (2 * Real.pi)⁻¹ *
          (∫ α in (0 : ℝ)..(2 * Real.pi), klrRadiusOp R (cylMap p u α)) ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * klrRadiusOp R (cylMap p u α₀)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * klrRadiusOp R (cylMap p u α₀)) =
          klrRadiusOp R (cylMap p u α₀) := by
        field_simp [ne_of_gt h2pi_pos]
      linarith
    exact lt_of_le_of_lt (hFp_id u hu)
      (mul_lt_mul_of_pos_right havg_ltM (Real.exp_pos _))
  have hpoh := pohozaev_1d_liouville_lower_bound hψ_cont hF_cont hF0 hF2
    huε_pos huε_le1 hM_pos hψ_deriv hF_deriv hFp_out hFp_all
  have hexp2 : Real.exp (ψ 2) = 1 / R (antipode2 p) := by
    simp only [ψ, r, cylAvg_two, Real.exp_neg, Real.exp_log (hR_pos (antipode2 p)), one_div]
  have hlhs_eq : 6 * (2 - u_ε) / (M_star * u_ε ^ 2) =
      3 * Real.cos (ε / 2) ^ 2 / (M_star * Real.sin (ε / 2) ^ 4) := by
    have h2sub : 2 - u_ε = 2 * Real.cos (ε / 2) ^ 2 := by
      change 2 - 2 * Real.sin (ε / 2) ^ 2 = _
      linarith [Real.sin_sq_add_cos_sq (ε / 2)]
    rw [h2sub]
    change 6 * (2 * Real.cos (ε / 2) ^ 2) / (M_star * (2 * Real.sin (ε / 2) ^ 2) ^ 2) = _
    field_simp [ne_of_gt hM_pos, ne_of_gt hsin]; ring
  rw [hexp2, hlhs_eq] at hpoh
  have hinv := (div_lt_div_iff₀ (by positivity) (hR_pos (antipode2 p))).mp hpoh
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Logarithmic-potential (`φ`) formulation of **Headline Theorem 4**, matching **Headline
Theorem 1** (`sharp_single_cap_barrier_upper_bound`) directly: for **every** (even
non-axisymmetric) `φ ∈ C²(S²)` solving `Δ_{S²} φ + 1 < (1/2) M₀(ω) e^{φ(ω)}` with `M₀ ≤ M_star` on
`S²` and `M₀ ≤ 0` outside `B̄_p(ε)` (`ε ∈ (0, π/2]`, `M_star > 0`),
`3 cos²(ε/2) / (M_star sin⁴(ε/2)) < e^{φ(-p)}`. -/
theorem universal_single_cap_phi_lower_bound
    (p : UnitSphere2) {ε M_star : ℝ} {M₀ φ : UnitSphere2 → ℝ}
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) (hM_pos : 0 < M_star)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_supp : ∀ ω, ¬ inClosedGeodesicCap p ε ω → M₀ ω ≤ 0)
    (hφ_c2 : IsC2OnSphere φ)
    (hφ_pde : ∀ ω, sphereLaplacian φ ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) :
    3 * Real.cos (ε / 2) ^ 2 / (M_star * Real.sin (ε / 2) ^ 4) <
      Real.exp (φ (antipode2 p)) := by
  let R : UnitSphere2 → ℝ := fun ω => 1 * Real.exp (-φ ω)
  have hR_c2 : IsC2OnSphere R := isC2OnSphere_radiusOfPhi 1 hφ_c2
  have hR_pos : ∀ ω, 0 < R ω := fun ω => by simp [R, Real.exp_pos]
  have hR_klr : ∀ ω, klrRadiusOp R ω < (1 / 2 : ℝ) * M₀ ω := by
    intro ω
    rw [klrRadiusOp_radiusOfPhi 1 one_ne_zero hφ_c2 ω]
    have hmul := mul_lt_mul_of_pos_left (hφ_pde ω) (show 0 < 1 * Real.exp (-φ ω) by positivity)
    have hcancel : (1 * Real.exp (-φ ω)) * ((1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) =
        (1 / 2 : ℝ) * M₀ ω := by
      have : Real.exp (-φ ω) * Real.exp (φ ω) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show (1 * Real.exp (-φ ω)) * ((1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) =
        (1 / 2 : ℝ) * M₀ ω * (Real.exp (-φ ω) * Real.exp (φ ω)) by ring,
        congrArg ((1 / 2 : ℝ) * M₀ ω * ·) this]
    rwa [hcancel] at hmul
  have hub := universal_single_cap_radius_upper_bound p hε0 hε_pi hM_pos
    hM_upper hM_supp hR_c2 hR_pos hR_klr
  have hsin : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (ε / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR_anti : R (antipode2 p) = 1 / Real.exp (φ (antipode2 p)) := by
    simp [R, Real.exp_neg, one_div]
  rw [hR_anti, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)] at hub
  rw [div_lt_iff₀ (by positivity)]
  linarith

end TruthMines.AnisotropicTrappedSurfaces

