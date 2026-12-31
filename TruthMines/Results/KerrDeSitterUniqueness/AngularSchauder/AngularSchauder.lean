/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalCutoffEquation
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicEhrling

/-! # Compact weighted angular Schauder estimate on cosine polynomials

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

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j

/-- The compact estimate with a one-order lower norm. All constants
are fixed before choosing the actual polynomial. -/
theorem exists_angularSchauder_lower (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      IsCosinePolynomial (u : ℝ × ℝ→ℝ) →
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+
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
  obtain ⟨T,hT,hrestrict⟩ := exists_circleRestriction_bound (i:=i) (j:=j) (m+2) α hα₁.le k⁻¹ 1
  obtain ⟨Cw,hCw,hwB⟩ := exists_zonalLift_cutoff_bound (m+1) α hα hα₁.le hχ hc
    (fun z hz => hnon hz)
  obtain ⟨C₀,hC₀,h₀B⟩ := exists_zonalLift_cutoff_bound (m+1) α hα hα₁.le hχ₀ hc₀
    (fun z hz => hs₀ hz)
  obtain ⟨_,_,hwHigh⟩ := exists_zonalLift_cutoff_bound (m+2) α hα hα₁.le hχ hc
    (fun z hz => hnon hz)
  obtain ⟨CF,hCF,hFB⟩ := exists_zonalLift_cutoff_bound m α hα hα₁.le hχ hc
    (fun z hz => hnon hz)
  let J : BoundedHolder P ℝ (m+1) α →L[ℝ] BoundedHolder P ℝ m α :=
    angularCommCLM hα₁.le k hχ hc
  let D := (2*|1-ν|+B₁+B₂)*Cw+‖J‖*C₀
  have hD : 0≤D := by dsimp [D]; positivity
  let C := 1+2*A*T*(CF+D)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u hu
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  let ul := u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le
  have hul : (ul : ℝ × ℝ→ℝ)=(u : ℝ × ℝ→ℝ) := BoundedHolder.coe_lowerHolder _ _ _
  have hpoly : IsCosinePolynomial (ul : ℝ × ℝ→ℝ) := by rw [hul]; exact hu
  have hL : IsCosinePolynomial ((L u).val : ℝ × ℝ→ℝ) := (zonalLift_operator hα hα₁.le k ν u hu).1
  obtain ⟨w,hw,_⟩ := hwHigh u.val hu
  obtain ⟨wl,hwl,hwlB⟩ := hwB ul hpoly
  obtain ⟨w₀,hw₀,hw₀B⟩ := h₀B ul hpoly
  obtain ⟨F,hF,hFB⟩ := hFB (L u).val hL
  rw [hul] at hwl hw₀
  have hwlow : w.lowerHolder (Nat.le_succ (m+1)) hα₁.le=wl := by
    apply BoundedHolder.ext
    intro z
    rw [BoundedHolder.coe_lowerHolder,congrFun hw z,congrFun hwl z]
    rfl
  have hwlow' : ‖w.lowerHolder (by omega : m≤m+2) hα₁.le‖≤2*‖wl‖ := by
    have he : w.lowerHolder (by omega : m≤m+2) hα₁.le=wl.lowerHolder (Nat.le_succ m) hα₁.le := by
      apply BoundedHolder.ext
      intro z
      rw [← hwlow,BoundedHolder.coe_lowerHolder,BoundedHolder.coe_lowerHolder,BoundedHolder.coe_lowerHolder]
    rw [he]
    exact BoundedHolder.lowerHolder_norm_le _ _ _
  have hre : (u.val : ℝ × ℝ→ℝ)=(w : P→ℝ) ∘ angularCircle i j k⁻¹ 1 := by
    funext z
    rw [Function.comp_apply,congrFun hw _,hone _ (angularCircle_mem_sphereProduct hk z),one_mul]
    exact (angularCircle_restrict (i:=i) (j:=j) (f:=u.val) (inv_pos.mpr hk) zero_lt_one hu z).symm
  have hrestr := hrestrict w u.val hre
  have hEq := zonal_cutoff_equation (i:=i) (j:=j) hα hα₁.le hδ' u hu hχ hc hs hone₀ a b hab w w₀ F hw hw₀ hF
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
  have hh := hS.trans (mul_le_mul_of_nonneg_left hbnd hA.le)
  have hh' : ‖w‖≤(1/2)*‖w‖+A*(CF*‖L u‖+D*‖ul‖) := by
    refine hh.trans_eq ?_
    rw [mul_add,mul_add,show A*(2*ε*‖w‖)=(2*A*ε)*‖w‖ by ring,hsmall]
    ring
  have hwB' : ‖w‖≤2*A*(CF*‖L u‖+D*‖ul‖) := by linarith
  change ‖u‖≤T*‖w‖ at hrestr
  refine (hrestr.trans (mul_le_mul_of_nonneg_left hwB' hT)).trans ?_
  have hL0 := norm_nonneg (L u)
  have hul0 := norm_nonneg ul
  change T*(2*A*(CF*‖L u‖+D*‖ul‖))≤C*(‖L u‖+‖ul‖)
  have hcoef : CF*‖L u‖+D*‖ul‖≤(CF+D)*(‖L u‖+‖ul‖) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hL0)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCF) hul0)
  calc
    _ ≤ T*(2*A*((CF+D)*(‖L u‖+‖ul‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoef (by positivity)) hT
    _ = (2*A*T*(CF+D))*(‖L u‖+‖ul‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (add_nonneg hL0 hul0)

/-- The actual compact Schauder estimate on the polynomial test class,
with the ordinary uniform norm of the function. -/
theorem exists_angularSchauder_polynomial (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      IsCosinePolynomial (u : ℝ × ℝ→ℝ) →
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+u.uniformNorm) := by
  obtain ⟨D,hD,h⟩ := exists_angularSchauder_lower (i:=i) (j:=j) m α hα hα₁ hk ν
  let ε := (2*D)⁻¹
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε' : D*ε=1/2 := by dsimp [ε]; field_simp
  obtain ⟨B,hB,he⟩ := evenPeriodic_Ehrling (m:=m+1) hα hα₁ hε
  refine ⟨2*D*(1+B),by positivity,?_⟩
  intro u hu
  have h' := (h u hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (he u)) hD.le)
  have h'' : ‖u‖≤(1/2)*‖u‖+D*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+B*u.uniformNorm) := by
    refine h'.trans_eq ?_
    rw [mul_add,mul_add,show D*(ε*‖u‖)=D*ε*‖u‖ by ring,hε']
    ring
  have h''' : ‖u‖≤2*D*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+B*u.uniformNorm) := by linarith
  refine h'''.trans ?_
  have hn₁ := mul_nonneg (show 0≤2*D*B by positivity) (norm_nonneg (weightedAngularOperator hα hα₁.le i j k ν u))
  have hn₂ := mul_nonneg (show 0≤2*D by positivity) u.uniformNorm_nonneg
  nlinarith

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
