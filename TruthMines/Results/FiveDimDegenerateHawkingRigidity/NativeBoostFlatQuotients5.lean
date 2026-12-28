/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryFlatDecay5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricQuotients5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma pderiv5_pow_native5 {U : Set Vec5} (hU : IsOpen U) {r : Vec5→ℝ}
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r U) (m : ℕ) (i : Fin 5)
    {z : Vec5} (hz : z∈U) :
    pderiv5 i (fun w=>r w^(m+1)) z=(m+1)*r z^m*pderiv5 i r z := by
  have hd := ((hr.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  unfold pderiv5 Coordinate.partialAlong
  rw [(hd.pow (m+1)).fderiv]
  simp [Nat.cast_add,smul_eq_mul]

/-- An ambient jet of order strictly below the normal-power factor
vanishes. This does not assume any angular differentiability
convention at the axes. -/
lemma iterPderiv5_radial_pow_zero {U : Set Vec5} (hU : IsOpen U)
    {r f : Vec5→ℝ} (hr : ContDiffOn ℝ (⊤ : ℕ∞) r U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec5} (hx : x∈U) (hrx : r x=0)
    (L : List (Fin 5)) {m : ℕ} (hm : L.length<m) :
    iterPderiv5 L (fun z=>r z^m*f z) x=0 := by
  induction L generalizing m f with
  | nil =>
    change r x^m*f x=0
    rw [hrx,zero_pow (Nat.ne_of_gt (by simpa using hm)),zero_mul]
  | cons i L ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    have hm' : L.length<m := by simp only [List.length_cons] at hm; omega
    rw [iterPderiv5_cons_mul hU i L (hr.pow (m+1)) hf hx]
    have hEq : (fun z=>pderiv5 i (fun w=>r w^(m+1)) z*f z)=ᶠ[𝓝 x]
        fun z=>r z^m*((m+1)*pderiv5 i r z*f z) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [pderiv5_pow_native5 hU hr m i hz]; ring
    rw [iterPderiv5_congr_nhds L hEq]
    rw [ih ((contDiffOn_const.mul (contDiffOn_pderiv5_of_isOpen hU hr i)).mul hf) hm',
      ih (contDiffOn_pderiv5_of_isOpen hU hf i) (by omega : L.length<m+1),add_zero]

lemma ambientFlat5_of_radial_iterates (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (h : ∀ k,∀ x∈S.horizonSet5,((radialDeriv5 S)^[k] f) x=0) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 f := by
  refine ⟨hf,fun x hx L=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := exists_smooth_radial_pow_quotient S (L.length+1) hf (fun k _=>h k)
  have he : f=ᶠ[𝓝 x] fun z=>S.r_fn (proj4 z)^(L.length+1)*Q z := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx.1] with z hz
    exact hEq z hz
  rw [iterPderiv5_congr_nhds L he]
  exact iterPderiv5_radial_pow_zero S.isOpen_collarDomain5
    (S.smooth_r.comp contDiff_proj4.contDiffOn fun _ hz=>hz) hQ hx.1 hx.2 L (by omega)

/-- Flatness of the product by signed distance implies flatness of the
smooth quotient, using the exact radial Leibniz rule. -/
lemma ambientFlat5_cancel_radial (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (h : AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>S.r_fn (proj4 z)*f z)) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 f := by
  apply ambientFlat5_of_radial_iterates S hf
  intro k x hx
  have he := (AmbientFlat5_iterate_radial S h (k+1)).2 x hx []
  change ((radialDeriv5 S)^[k+1] (fun z=>S.r_fn (proj4 z)*f z)) x=0 at he
  rw [iterate_radialDeriv5_r_mul S hf k hx.1,hx.2,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma ambientFlat5_cancel_radial_pow (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5) (m : ℕ)
    (h : AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>S.r_fn (proj4 z)^m*f z)) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 f := by
  induction m with
  | zero =>
    exact h.congr_on S.isOpen_collarDomain5 (fun _ hx=>hx.1) fun z _=>by simp
  | succ m ih =>
    have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>S.r_fn (proj4 z)) S.collarDomain5 :=
      S.smooth_r.comp contDiff_proj4.contDiffOn fun _ hz=>hz
    apply ih
    apply ambientFlat5_cancel_radial S ((hr.pow m).mul hf)
    exact h.congr_on S.isOpen_collarDomain5 (fun _ hx=>hx.1) fun z _=>by
      change S.r_fn (proj4 z)^(m+1)*f z=S.r_fn (proj4 z)*(S.r_fn (proj4 z)^m*f z)
      rw [pow_succ]; ring

lemma ambientFlat5_cancel_calibrated_pow
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5) (m : ℕ)
    (h : AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>calR5 S g z^m*f z)) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 f := by
  apply ambientFlat5_cancel_radial_pow S hf m
  apply (h.mul_right S.isOpen_collarDomain5 (fun _ hx=>hx.1)
    ((contDiffOn_collingFactor5 D).pow m)).congr_on S.isOpen_collarDomain5 (fun _ hx=>hx.1)
  intro z _
  change (S.r_fn (proj4 z)/collingFactor4 S g (proj4 z))^m*f z*collingFactor4 S g (proj4 z)^m=S.r_fn (proj4 z)^m*f z
  rw [div_pow]
  field_simp [(collingFactor4_pos S g (proj4 z)).ne']

lemma pderiv5_zero_of_spatial5 {f : Vec4→ℝ} {x : Vec5}
    (hf : DifferentiableAt ℝ f (proj4 x)) :
    pderiv5 0 (fun z=>f (proj4 z)) x=0 := by
  have hp : proj4=(spatialProj45CLM : Vec5→Vec4) :=
    funext fun z=>(spatialProj45CLM_apply z).symm
  unfold pderiv5 Coordinate.partialAlong
  change (fderiv ℝ (f ∘ proj4) x) (basisVec5 0)=0
  rw [hp] at hf ⊢
  rw [(hf.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,spatialProj45CLM_apply]
  have hz : spatialProj45CLM (basisVec5 0)=0 := by
    rw [spatialProj45CLM_apply]
    ext i; fin_cases i <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]
  rw [hz,map_zero]

lemma pderiv5_zero_calR_pow5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (m : ℕ) {x : Vec5} (hx : x∈S.collarDomain5) :
    pderiv5 0 (fun z=>calR5 S g z^m) x=0 :=
  pderiv5_zero_of_spatial5 ((((contDiffOn_calR4 D).pow m).contDiffAt
    (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))

/-- The first time derivative of a smooth normalized lapse quotient is
flat, even though the quotient removed two powers of the radial
variable. The same argument applies to the mixed tangent quotient. -/
lemma normalized_time_jet_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {F Q : Vec5→ℝ}
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q S.collarDomain5) (m : ℕ)
    (hEq : ∀ z∈S.collarDomain5,F z=calR5 S g z^m*Q z)
    (hflat : AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 F)) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 Q) := by
  apply ambientFlat5_cancel_calibrated_pow D
    (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 hQ 0) m
  apply hflat.congr_on S.isOpen_collarDomain5 (fun _ hx=>hx.1)
  intro z hz
  have he : F=ᶠ[𝓝 z] fun w=>calR5 S g w^m*Q w := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hz] with w hw
    exact hEq w hw
  rw [pderiv5_congr_nhds he 0,pderiv5_mul
      ((((contDiffOn_calR5 D).pow m).contDiffAt (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp))
      ((hQ.contDiffAt (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp)) 0,
      pderiv5_zero_calR_pow5 D m hz,zero_mul,zero_add]

lemma nativeMetric_time_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 (fun z=>g z i j)) := by
  refine ⟨contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (D.vacuum.smooth i j) 0,
    fun x hx L=>?_⟩
  have he := ambient_lieDeriv_K_jet_zero_on_horizon D x hx i j L
  have hf : (fun z=>lieDerivMetric5 horizonNullGen5 g z i j)=pderiv5 0 (fun z=>g z i j) :=
    funext fun z=>lieDerivMetric5_horizonNullGen5_eq g z i j
  rw [hf] at he
  exact he

lemma boostTangentVec5_time_derivative_zero (S : CompactT2HorizonShell3)
    (i : Fin 4) (j : Fin 5) {x : Vec5} (hx : x∈S.collarDomain5) :
    pderiv5 0 (fun z=>boostTangentVec5 S i z j) x=0 := by
  let f : Vec4→ℝ := fun X=>embed4_5 0 (S.tangentProj4 X (basisVec4 i)) j
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun X=>S.tangentProj4 X (basisVec4 i)) S.U_shell := by
    simp_rw [←tangentProj4CLM_apply]
    exact (tangentProj4CLM_smooth S).clm_apply contDiffOn_const
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell :=
    (proj5CLM j).contDiff.comp_contDiffOn (embedSection_smooth.comp_contDiffOn hs)
  exact pderiv5_zero_of_spatial5 ((hf.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))

theorem native_boost_quotient_time_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 A) ∧
      ∀ i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 (B i)) := by
  constructor
  · exact normalized_time_jet_flat5 D hAs 2 hA (nativeMetric_time_flat5 D.toFiveDimJetHorizonCollarData 0 0)
  · intro i
    let f : Vec5→ℝ := fun z=>∑ j : Fin 5,g z 0 j*boostTangentVec5 S i z j
    have he (z : Vec5) :
        f z=bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z) := by
      simp [f,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
    apply normalized_time_jet_flat5 D (hBs i) 1 (F:=f)
    · intro z hz; simpa only [pow_one] using (he z).trans (hB i z hz)
    · have hsum : AmbientFlat5 S.collarDomain5 S.horizonSet5
          (fun z=>∑ j : Fin 5,pderiv5 0 (fun w=>g w 0 j) z*boostTangentVec5 S i z j) :=
        AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun j _=>
          (nativeMetric_time_flat5 D.toFiveDimJetHorizonCollarData 0 j).mul_right
            S.isOpen_collarDomain5 (fun _ h=>h.1)
            ((proj5CLM j).contDiff.comp_contDiffOn (boostTangentVec5_smooth S i))
      apply hsum.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
      intro z hz
      have hD (j : Fin 5) := ((D.vacuum.smooth 0 j).contDiffAt
        (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp)
      have hV (j : Fin 5) : DifferentiableAt ℝ (fun w=>boostTangentVec5 S i w j) z := (((proj5CLM j).contDiff.comp_contDiffOn
        (boostTangentVec5_smooth S i)).contDiffAt
        (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp)
      unfold f
      rw [pderiv5_sum univ (f:=fun j w=>g w 0 j*boostTangentVec5 S i w j) (fun j _=>(hD j).mul (hV j)) 0]
      refine Finset.sum_congr rfl fun j _=>?_
      rw [pderiv5_mul (hD j) (hV j) 0,boostTangentVec5_time_derivative_zero S i j hz,mul_zero,add_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
