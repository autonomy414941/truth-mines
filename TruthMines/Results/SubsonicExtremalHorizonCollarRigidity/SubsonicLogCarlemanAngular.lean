/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanEnergy
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanDensity

/-!
# True angular coercivity and subsonic quadratic bound

The angular energy is the exact positive section-metric inverse
quadratic form. The actual axis-inclusive subsonic inequality is
expressed in the native logarithmic derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma angularPrincipalLift_quadratic (Q:Matrix (Fin 3) (Fin 3) ℝ) (v:E) :
    (∑ i:I,∑ j:I,angularPrincipalLift Q i j*v j*v i)=
      let ξ:=fun a:Fin 3=>v (angularIndex a)
      ξ⬝ᵥ(Q*ᵥξ) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [angularPrincipalLift_left_zero,angularPrincipalLift_left_one,zero_mul,
    Finset.sum_const_zero,zero_add]
  have he(a:Fin 3):(∑ j:I,angularPrincipalLift Q (angularIndex a) j*v j*v (angularIndex a))=
      ∑ b:Fin 3,Q a b*v (angularIndex b)*v (angularIndex a) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp
  change (∑ a:Fin 3,∑ j:I,angularPrincipalLift Q (angularIndex a) j*v j*v (angularIndex a))=_
  simp_rw [he]
  unfold dotProduct Matrix.mulVec
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

lemma angularLift_direction (V:E→(Fin 3→ℝ)) (u:E→ℝ) (z:E) :
    cylDirection (fun y=>angularLift (V y)) u z=
      V z ⬝ᵥ (fun a:Fin 3=>D (angularIndex a) u z) := by
  unfold cylDirection dotProduct
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def chartLeadingAngularPrincipal3 (g:MetricField) (Γ:E4→ℝ) (z:E) : Matrix (Fin 3) (Fin 3) ℝ :=
  c.chartHorizonGamma Γ z • (c.chartHorizonAngularMetric g z)⁻¹

lemma chartLeadingAngularPrincipal3_posDef {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    (c.chartLeadingAngularPrincipal3 g Γ z).PosDef := by
  let γ:=c.chartHorizonAngularMetric g z
  let G:=c.chartHorizonGamma Γ z
  have hγ:γ.PosDef:=c.angularMetric_posDef hg.toGaussianNullVacuumData4 (c.chartHorizonDomain_mem hz)
  have hG:0<G:=hg.pos_Γ _ (c.chartHorizonPoint_mem_projected hz)
  have hI:γ⁻¹.PosDef:=hγ.inv
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · change (G • γ⁻¹).IsHermitian
    change (G • γ⁻¹)ᴴ=G • γ⁻¹
    rw [Matrix.conjTranspose_smul,star_trivial,hI.isHermitian.eq]
  · intro v hv
    rw [show c.chartLeadingAngularPrincipal3 g Γ z=G • γ⁻¹ from rfl,
      Matrix.smul_mulVec,dotProduct_smul]
    simpa [smul_eq_mul] using mul_pos hG ((Matrix.posDef_iff_dotProduct_mulVec.mp hI).2 hv)

lemma chartLeadingAngularPrincipal3_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (a b:Fin 3) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLeadingAngularPrincipal3 g Γ z a b) c.chartHorizonDomain := by
  exact c.chartLeadingAngularPrincipal_smooth hg (angularIndex a) (angularIndex b)

lemma chartLeadingAngularPrincipal_quadratic (g:MetricField) (Γ:E4→ℝ) (u:E→ℝ) (z:E) :
    cylQuadratic (c.chartLeadingAngularPrincipal g Γ) u z=
      let ξ:=fun a:Fin 3=>D (angularIndex a) u z
      ξ⬝ᵥ(c.chartLeadingAngularPrincipal3 g Γ z*ᵥξ) :=
  angularPrincipalLift_quadratic (c.chartLeadingAngularPrincipal3 g Γ z) (fun i=>D i u z)

theorem chartLeadingAngular_compact_coercivity {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆c.chartHorizonDomain) :
    ∃ c₀>0,∀ z∈K,∀ v:E,c₀*(∑ a:Fin 3,(v (angularIndex a))^2)≤
      ∑ i:I,∑ j:I,c.chartLeadingAngularPrincipal g Γ z i j*v j*v i := by
  obtain ⟨c₀,hc,h⟩:=compact_angular_posDef_bound hK
    (fun a b=>(c.chartLeadingAngularPrincipal3_smooth hg a b).continuousOn.mono hKW)
    (fun z hz=>c.chartLeadingAngularPrincipal3_posDef hg (hKW hz))
  refine ⟨c₀,hc,?_⟩
  intro z hz v
  unfold chartLeadingAngularPrincipal
  rw [angularPrincipalLift_quadratic]
  exact h z hz (fun a=>v (angularIndex a))

/-- Actual all-angle subsonic inequality, with the genuine axial
derivative retained for the helical system estimate. -/
theorem chartLeadingAngular_subsonic {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) :
    ∃ C≥0,∀ z∈c.chartHorizonDomain,∀ u:E→ℝ,
    (cylDirection (c.chartLeadingDrift k) u z)^2≤
      (1-δ/2)*cylQuadratic (c.chartLeadingAngularPrincipal g Γ) u z+
      C*(cylDirection (c.chartLeadingDrift S.rotGen) u z)^2 := by
  obtain ⟨C,hC,h⟩:=horizon_subsonic_angular_bound_projected hg hΩ
  refine ⟨C,hC,?_⟩
  intro z hz u
  let ξ:=fun a:Fin 3=>D (angularIndex a) u z
  have he:=h c z (c.chartHorizonDomain_mem hz) ξ
  unfold chartLeadingDrift
  rw [angularLift_direction,angularLift_direction,c.chartLeadingAngularPrincipal_quadratic]
  change _≤(1-δ/2)*(ξ⬝ᵥ(c.chartLeadingAngularPrincipal3 g Γ z*ᵥξ))+_
  unfold chartLeadingAngularPrincipal3 chartHorizonGamma chartHorizonAngularMetric
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact he

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
