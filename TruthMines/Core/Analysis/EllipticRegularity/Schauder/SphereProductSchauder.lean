/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductLaplace
public import TruthMines.Core.Analysis.HolderSpaces.CompactSupportEhrling

/-! # Compact Schauder estimate on arbitrary functions on a product of spheres

The actual product of spheres is covered by compact Euclidean
cutoffs. The small radial errors are absorbed in the whole-space
elliptic estimate. Ehrling interpolation removes the lower-order
norm. No top-order large-Hölder density is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

open Set Filter InnerProductSpace
open scoped NNReal ContDiff Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j

private theorem scalar_schauder_absorb {A ε T CF D U W S F G : ℝ}
    (hA : 0<A) (hT : 0≤T) (hCF : 0≤CF) (hD : 0≤D) (hsmall : 2*A*ε=1/2)
    (hF : 0≤F) (hG : 0≤G)
    (hS : W≤A*S) (hbnd : S≤2*ε*W+CF*F+D*G) (hrestr : U≤T*W) :
    U≤(1+2*A*T*(CF+D))*(F+G) := by
  have hh := hS.trans (mul_le_mul_of_nonneg_left hbnd hA.le)
  have hh' : W≤(1/2)*W+A*(CF*F+D*G) := by
    refine hh.trans_eq ?_
    rw [mul_add,mul_add,show A*(2*ε*W)=(2*A*ε)*W by ring,hsmall]
    ring
  have hw : W≤2*A*(CF*F+D*G) := by linarith
  have hcoef : CF*F+D*G≤(CF+D)*(F+G) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hF)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCF) hG)
  calc
    _ ≤ T*(2*A*(CF*F+D*G)) := hrestr.trans (mul_le_mul_of_nonneg_left hw hT)
    _ ≤ T*(2*A*((CF+D)*(F+G))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoef (by positivity)) hT
    _ = (2*A*T*(CF+D))*(F+G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hF hG)

/-- The compact estimate with a one-order lower norm. All constants
are fixed before choosing the actual sphere function. -/
theorem exists_sphereProductSchauder_lower (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (base : SphereProductCutoff i j k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : SphereProductHolder base (m+2) α,
      ‖u‖≤C*(‖SphereProductHolder.laplaceCLM hk hα₁.le base ν u‖+
        ‖u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le‖) := by
  let R : BoundedHolder P ℝ m α →L[ℝ] BoundedHolder P ℝ (m+2) α :=
    heatResolventCLM zero_lt_one hα hα₁
  let A := ‖R‖+1
  have hA : 0<A := by dsimp [A]; positivity
  let ε := (4*A)⁻¹
  have hε : 0<ε := by dsimp [ε]; positivity
  have hsmall : 2*A*ε=1/2 := by dsimp [ε]; field_simp; norm_num
  obtain ⟨d₁,hd₁,hp₁⟩ := exists_sumLap_perturbation m α hα₁.le (angularLeftBasis i j) hε
  obtain ⟨d₂,hd₂,hp₂⟩ := exists_sumLap_perturbation m α hα₁.le (angularRightBasis i j) hε
  obtain ⟨δ,hδ,hδ',a,b,ha,hb,hab⟩ := exists_angular_freeze (i:=i) (j:=j) m α hα₁ hk hd₁ hd₂
  obtain ⟨B₁,hB₁,hB⟩ := hp₁ a ha
  obtain ⟨B₂,hB₂,hB'⟩ := hp₂ b hb
  obtain ⟨χ,χ₀,hχ,hc,hs,hone,hχ₀,hc₀,hs₀,hone₀⟩ := exists_zonal_cutoffs (i:=i) (j:=j) hk hδ hδ'
  have hnon : tsupport χ⊆nonzeroProduct := hs.trans (thinProduct_nonzero hδ')
  let baseMap : BoundedHolder P ℝ (m+2) α →L[ℝ] BoundedHolder P ℝ (m+2) α :=
    radialCutoffCLM hα₁.le k base.smooth base.compact base.nonzero
  let highMap : BoundedHolder P ℝ (m+2) α →L[ℝ] BoundedHolder P ℝ (m+2) α :=
    radialCutoffCLM hα₁.le k hχ hc hnon
  let lowMap : BoundedHolder P ℝ (m+1) α →L[ℝ] BoundedHolder P ℝ (m+1) α :=
    radialCutoffCLM hα₁.le k hχ hc hnon
  let outerMap : BoundedHolder P ℝ (m+1) α →L[ℝ] BoundedHolder P ℝ (m+1) α :=
    radialCutoffCLM hα₁.le k hχ₀ hc₀ hs₀
  let rhsMap : BoundedHolder P ℝ m α →L[ℝ] BoundedHolder P ℝ m α :=
    radialCutoffCLM hα₁.le k hχ hc hnon
  have baseFormula (u : BoundedHolder P ℝ (m+2) α) (z : P) :
      baseMap u z=base.toFun z*u (sphereRadialProjection k z) :=
    radialCutoffCLM_apply hα₁.le k base.smooth base.compact base.nonzero u z
  have highFormula (u : BoundedHolder P ℝ (m+2) α) (z : P) :
      highMap u z=χ z*u (sphereRadialProjection k z) :=
    radialCutoffCLM_apply hα₁.le k hχ hc hnon u z
  have lowFormula (u : BoundedHolder P ℝ (m+1) α) (z : P) :
      lowMap u z=χ z*u (sphereRadialProjection k z) :=
    radialCutoffCLM_apply hα₁.le k hχ hc hnon u z
  have outerFormula (u : BoundedHolder P ℝ (m+1) α) (z : P) :
      outerMap u z=χ₀ z*u (sphereRadialProjection k z) :=
    radialCutoffCLM_apply hα₁.le k hχ₀ hc₀ hs₀ u z
  have rhsFormula (u : BoundedHolder P ℝ m α) (z : P) :
      rhsMap u z=χ z*u (sphereRadialProjection k z) :=
    radialCutoffCLM_apply hα₁.le k hχ hc hnon u z
  clear_value baseMap highMap lowMap outerMap rhsMap
  let T := ‖baseMap‖
  have hT : 0≤T := norm_nonneg _
  let Cw := ‖lowMap‖
  let C₀ := ‖outerMap‖
  let CF := ‖rhsMap‖
  have hCF : 0≤CF := norm_nonneg _
  let J : BoundedHolder P ℝ (m+1) α →L[ℝ] BoundedHolder P ℝ m α :=
    angularCommCLM hα₁.le k hχ hc
  let D := (2*|1-ν|+B₁+B₂)*Cw+‖J‖*C₀
  have hD : 0≤D := by dsimp [D]; positivity
  let C := 1+2*A*T*(CF+D)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u
  let L : SphereProductHolder base (m+2) α →L[ℝ] SphereProductHolder base m α :=
    SphereProductHolder.laplaceCLM hk hα₁.le base ν
  let ul : BoundedHolder P ℝ (m+1) α := u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le
  have hul_eq : ul=u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le := rfl
  have hul : (ul : P→ℝ)=(u.val : P→ℝ) := BoundedHolder.coe_lowerHolder _ _ _
  clear_value ul
  let w := highMap u.val
  let wl := lowMap ul
  let w₀ := outerMap ul
  let F := rhsMap (L u).val
  have hw (z) := highFormula u.val z
  have hwl (z) := lowFormula ul z
  have hw₀ (z) := outerFormula ul z
  have hF (z) := rhsFormula (L u).val z
  have hwlB : ‖wl‖≤Cw*‖ul‖ := lowMap.le_opNorm _
  have hw₀B : ‖w₀‖≤C₀*‖ul‖ := outerMap.le_opNorm _
  have hFB : ‖F‖≤CF*‖L u‖ := rhsMap.le_opNorm _
  have hw' : (w:P→ℝ)=fun z=>χ z*SphereProductHolder.homogeneous u z := funext hw
  have hw₀' : (w₀:P→ℝ)=fun z=>χ₀ z*SphereProductHolder.homogeneous u z := by
    funext z
    rw [hw₀,congrFun hul]
    rfl
  have hF' : (F:P→ℝ)=fun z=>χ z*SphereProductHolder.homogeneous (L u) z := funext hF
  have hwlow : w.lowerHolder (Nat.le_succ (m+1)) hα₁.le=wl := by
    apply BoundedHolder.ext
    intro z
    rw [BoundedHolder.coe_lowerHolder,hw,hwl,congrFun hul]
  have hwlow' : ‖w.lowerHolder (by omega : m≤m+2) hα₁.le‖≤2*‖wl‖ := by
    have he : w.lowerHolder (by omega : m≤m+2) hα₁.le=wl.lowerHolder (Nat.le_succ m) hα₁.le := by
      apply BoundedHolder.ext
      intro z
      rw [← hwlow,BoundedHolder.coe_lowerHolder,BoundedHolder.coe_lowerHolder,BoundedHolder.coe_lowerHolder]
    rw [he]
    exact BoundedHolder.lowerHolder_norm_le _ _ _
  let v := baseMap w
  have hv (z) := baseFormula w z
  have hvn : ‖v‖≤T*‖w‖ := baseMap.le_opNorm _
  have hve : v=u.val := by
    apply BoundedHolder.ext
    intro z
    rw [hv,SphereProductHolder.radial_formula u z]
    by_cases hz : z∈tsupport base.toFun
    · have hp := sphereRadialProjection_mem hk (base.nonzero hz)
      rw [hw,hone _ hp,one_mul,sphereRadialProjection_fixed hk hp]
    · rw [base.zero_off hz,zero_mul,zero_mul]
  have hrestr : ‖u‖≤T*‖w‖ := by
    rw [hve] at hvn
    exact hvn
  have hEq := radial_cutoff_equation hα₁.le (SphereProductHolder.homogeneous u)
    (SphereProductHolder.homogeneous (L u)) hχ hc hs hone₀
    (fun z hz=>(SphereProductHolder.homogeneous_smoothAt u (hnon hz)).of_le (by simp))
    (fun z hz=>SphereProductHolder.laplaceCLM_homogeneous hk hα₁.le ν u (hnon hz))
    a b hab w w₀ F hw' hw₀' hF'
  have hInv : w=R (shiftedLaplaceCLM 1 hα₁.le w) := (heatResolvent_shiftedLaplace zero_lt_one hα hα₁ w).symm
  have hS : ‖w‖≤A*‖shiftedLaplaceCLM 1 hα₁.le w‖ := by
    calc
      _ = ‖R (shiftedLaplaceCLM 1 hα₁.le w)‖ := congrArg norm hInv
      _ ≤ ‖R‖*‖shiftedLaplaceCLM 1 hα₁.le w‖ := R.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (norm_nonneg _)
  let S := shiftedLaplaceCLM 1 hα₁.le w
  have hRHS : ‖S‖≤2*|1-ν| * ‖wl‖+‖F‖+‖J‖*‖w₀‖+
      (ε*‖w‖+B₁*‖wl‖)+(ε*‖w‖+B₂*‖wl‖) := by
    change ‖shiftedLaplaceCLM 1 hα₁.le w‖≤_
    rw [hEq]
    have h₁ : ‖(1-ν) • w.lowerHolder (by omega : m≤m+2) hα₁.le‖≤2*|1-ν| * ‖wl‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hwlow' (abs_nonneg _)).trans_eq (by ring)
    have h₂ : ‖BoundedHolder.mulHolder hα₁.le a (sumLapCLM (angularLeftBasis i j) w)‖≤ε*‖w‖+B₁*‖wl‖ := by
      simpa only [hwlow] using hB w
    have h₃ : ‖BoundedHolder.mulHolder hα₁.le b (sumLapCLM (angularRightBasis i j) w)‖≤ε*‖w‖+B₂*‖wl‖ := by
      simpa only [hwlow] using hB' w
    exact ((((_root_.norm_sub_le _ _).trans (add_le_add (_root_.norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (_root_.norm_sub_le _ _) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (_root_.norm_sub_le _ _) le_rfl) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (add_le_add h₁ le_rfl) (J.le_opNorm w₀)) h₂) h₃)
  have hbnd : ‖S‖≤2*ε*‖w‖+CF*‖L u‖+D*‖ul‖ := by
    refine hRHS.trans ?_
    have hwt := mul_le_mul_of_nonneg_left hwlB (show 0≤2*|1-ν|+B₁+B₂ by positivity)
    have h₀t := mul_le_mul_of_nonneg_left hw₀B (norm_nonneg J)
    change ‖F‖≤CF*‖L u‖ at hFB
    calc
      _ = 2*ε*‖w‖+‖F‖+(2*|1-ν|+B₁+B₂)*‖wl‖+‖J‖*‖w₀‖ := by ring
      _ ≤ 2*ε*‖w‖+CF*‖L u‖+(2*|1-ν|+B₁+B₂)*(Cw*‖ul‖)+‖J‖*(C₀*‖ul‖) :=
        add_le_add (add_le_add (add_le_add le_rfl hFB) hwt) h₀t
      _ = _ := by dsimp only [D]; ring
  rw [← hul_eq]
  change ‖u‖≤(1+2*A*T*(CF+D))*(‖L u‖+‖ul‖)
  exact scalar_schauder_absorb hA hT hCF hD hsmall (norm_nonneg (L u)) (norm_nonneg ul)
    hS hbnd hrestr

/-- Genuine compact Schauder estimate on the entire round product.
The Hölder norm on actual sphere functions is the equivalent embedded
norm associated with any admissible cutoff, as above. No zonal
invariance is imposed on the input. -/
theorem exists_sphereProductSchauder (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (base : SphereProductCutoff i j k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : SphereProductHolder base (m+2) α,
      ‖u‖≤C*(‖SphereProductHolder.laplaceCLM hk hα₁.le base ν u‖+u.val.uniformNorm) := by
  obtain ⟨D,hD,h⟩ := exists_sphereProductSchauder_lower m α hα hα₁ hk base ν
  let ε := (2*D)⁻¹
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε' : D*ε=1/2 := by dsimp [ε]; field_simp
  obtain ⟨B,hB,he⟩ := compactSupport_Ehrling (E:=P) (m:=m+1) hα hα₁ hε
    (tsupport base.toFun) base.compact
  refine ⟨2*D*(1+B),by positivity,?_⟩
  intro u
  have hzero (z : P) (hz : z∉tsupport base.toFun) : u.val z=0 := by
    rw [SphereProductHolder.radial_formula u z,base.zero_off hz,zero_mul]
  have h' := (h u).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (he u.val hzero)) hD.le)
  let L : SphereProductHolder base (m+2) α →L[ℝ] SphereProductHolder base m α :=
    SphereProductHolder.laplaceCLM hk hα₁.le base ν
  have hh : ‖u‖≤(1/2)*‖u‖+D*(‖L u‖+B*u.val.uniformNorm) := by
    refine h'.trans_eq ?_
    change D*(‖L u‖+(ε*‖u‖+B*u.val.uniformNorm))=_
    rw [mul_add,mul_add,← mul_assoc,hε']
    ring
  have hbound : ‖u‖≤2*D*(‖L u‖+B*u.val.uniformNorm) := by linarith
  refine hbound.trans ?_
  have hpos : 0≤2*D := by positivity
  change 2*D*(‖L u‖+B*u.val.uniformNorm)≤2*D*(1+B)*(‖L u‖+u.val.uniformNorm)
  calc
    _ ≤ 2*D*((1+B)*‖L u‖+(1+B)*u.val.uniformNorm) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (by nlinarith [norm_nonneg (L u)])
          (mul_le_mul_of_nonneg_right (by linarith) u.val.uniformNorm_nonneg)) hpos
    _ = _ := by ring

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
