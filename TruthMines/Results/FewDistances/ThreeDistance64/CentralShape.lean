module

public import TruthMines.Results.FewDistances.ThreeDistance64.TailWholeInterval
public import TruthMines.Results.FewDistances.ThreeDistance64.CentralSectorVariation

/-! # Signed central-sector charts of actual projected directions -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

/-- The fixed edge sign is weak at the common median ray. -/
def inCentralCone (η σ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < σ*p.2 ∧ 0≤η*p.1 ∧ |p.1| ≤ (32/3)*|p.2|

theorem inCentralCone_smul {η σ a : ℝ} {p : ℝ × ℝ} (ha : 0<a)
    (h : inCentralCone η σ p) : inCentralCone η σ (a • p) := by
  change 0<σ*(a*p.2) ∧ 0≤η*(a*p.1) ∧ |a*p.1|≤(32/3)*|a*p.2|
  rw [show σ*(a*p.2)=a*(σ*p.2) by ring,show η*(a*p.1)=a*(η*p.1) by ring,
    abs_mul,abs_mul,abs_of_pos ha,show (32/3:ℝ)*(a*|p.2|)=a*((32/3)*|p.2|) by ring]
  exact ⟨mul_pos ha h.1,mul_nonneg ha.le h.2.1,mul_le_mul_of_nonneg_left h.2.2 ha.le⟩

theorem inCentralCone_of_sector {x : ℝ} (hx : 0≤x) (h : smallSectorIndex x%3≠0) :
    let σ := (-1:ℝ)^(smallSectorIndex x/3)
    let η := if smallSectorIndex x%3=1 then σ else -σ
    inCentralCone η σ (liftedHexPhase x) := by
  have H := small_sector_coordinate_shape hx
  dsimp only at H ⊢
  rw [if_neg h] at H
  refine ⟨H.1,?_,H.2.1⟩
  by_cases hh : smallSectorIndex x%3=1
  · rw [if_pos hh]
    simpa only [if_pos hh] using H.2.2
  · rw [if_neg hh,neg_mul]
    exact neg_nonneg.mpr (by simpa only [if_neg hh] using H.2.2)

theorem centralXY_coeff_repr (η σ x z : ℝ) :
    let t : Fin 3 → ℝ := ![σ,η*x-σ/2,-η*x-σ/2]
    (∑ i,t i=0) ∧ (t 0=σ) ∧ t 1-t 2=2*η*x ∧
      physicalHexLift P U D (centralXY η σ x) z=z • (U-D)+∑ i,t i • P i := by
  dsimp only
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change (σ+(η*x-σ/2)+(-η*x-σ/2)=0) ∧ σ=σ ∧
    (η*x-σ/2-(-η*x-σ/2)=2*η*x) ∧ _
  refine ⟨by ring,rfl,by ring,?_⟩
  unfold physicalHexLift centralXY
  change ((2*η*x)/2) • (P 1-P 2)+σ • (P 0-(1/2:ℝ) • (P 1+P 2))+z • (U-D)=
    z • (U-D)+(σ • P 0+(η*x-σ/2) • P 1+(-η*x-σ/2) • P 2)
  module

theorem EquilateralBipyramid.centralXY_weak_norm
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {η σ x z : ℝ} (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) (hx : 0≤x) :
    max (1/2) (x/2+1/4)≤‖physicalHexLift P U D (centralXY η σ x) z‖/r := by
  let t : Fin 3 → ℝ := ![σ,η*x-σ/2,-η*x-σ/2]
  obtain ⟨ht,hσ',hx',he⟩ := centralXY_coeff_repr (P := P) (U := U) (D := D) η σ x z
  change t 0=σ at hσ'
  change t 1-t 2=2*η*x at hx'
  change physicalHexLift P U D (centralXY η σ x) z=z • (U-D)+∑ i,t i • P i at he
  have hσa : |t 0|=1 := by rw [hσ']; rcases hσ with hh|hh <;> rw [hh] <;> norm_num
  have hηa : |η|=1 := by rcases hη with hh|hh <;> rw [hh] <;> norm_num
  have H := M.central_weak_norm_bound B t ht hσa z
  rw [hx',abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hηa,mul_one,abs_of_nonneg hx,← he] at H
  convert H using 1 <;> ring

theorem LocalSilhouette.centralXY_strong_norm
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    {η σ x z : ℝ} (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) (hx : 0≤x)
    (L : LocalSilhouette P U D (physicalHexLift P U D (centralXY η σ x) z))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    min (2*x-1) (19/5)≤‖physicalHexLift P U D (centralXY η σ x) z‖/r := by
  let t : Fin 3 → ℝ := ![σ,η*x-σ/2,-η*x-σ/2]
  obtain ⟨ht,hσ',hx',he⟩ := centralXY_coeff_repr (P := P) (U := U) (D := D) η σ x z
  change t 0=σ at hσ'
  change t 1-t 2=2*η*x at hx'
  change physicalHexLift P U D (centralXY η σ x) z=z • (U-D)+∑ i,t i • P i at he
  have hσa : |t 0|=1 := by rw [hσ']; rcases hσ with hh|hh <;> rw [hh] <;> norm_num
  have hηa : |η|=1 := by rcases hη with hh|hh <;> rw [hh] <;> norm_num
  rw [he] at L
  have H := L.central_strong_norm_bound M B h12 hε t ht hσa z hU hD
  rwa [hx',abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hηa,mul_one,abs_of_nonneg hx,← he] at H

noncomputable def AxialChart.centralCoeff (C : AxialChart P U D) (σ : ℝ) (d : E) :=
  σ*(C.hexProjected (fun _ => 0) d).2
noncomputable def AxialChart.centralSlope (C : AxialChart P U D) (η σ : ℝ) (d : E) :=
  η*(C.hexProjected (fun _ => 0) d).1/(2*C.centralCoeff σ d)
noncomputable def AxialChart.centralHeight (C : AxialChart P U D) (σ : ℝ) (d : E) :=
  C.height d/C.centralCoeff σ d

theorem AxialChart.central_shape (C : AxialChart P U D)
    {η σ : ℝ} (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) {d : E}
    (hd : inCentralCone η σ (C.hexProjected (fun _ => 0) d)) :
    0<C.centralCoeff σ d ∧ 0≤C.centralSlope η σ d ∧ C.centralSlope η σ d≤16/3 ∧
    C.hexProjected (fun _ => 0) d=C.centralCoeff σ d • centralXY η σ (C.centralSlope η σ d) ∧
    d=C.centralCoeff σ d • physicalHexLift P U D
      (centralXY η σ (C.centralSlope η σ d)) (C.centralHeight σ d) := by
  let p := C.hexProjected (fun _ => 0) d
  let l := C.centralCoeff σ d
  let x := C.centralSlope η σ d
  let z := C.centralHeight σ d
  have hl : 0<l := hd.1
  have hηη : η*η=1 := by rcases hη with hh|hh <;> rw [hh] <;> norm_num
  have hσσ : σ*σ=1 := by rcases hσ with hh|hh <;> rw [hh] <;> norm_num
  have absη : |η|=1 := by rcases hη with hh|hh <;> rw [hh] <;> norm_num
  have absσ : |σ|=1 := by rcases hσ with hh|hh <;> rw [hh] <;> norm_num
  change 0<σ*p.2 ∧ 0≤η*p.1 ∧ |p.1| ≤ (32/3)*|p.2| at hd
  have hx : 0≤x := div_nonneg hd.2.1 (by positivity)
  have hx' : x≤16/3 := by
    change η*p.1/(2*l)≤_
    rw [div_le_iff₀ (by positivity)]
    have ha : η*p.1=|p.1| := by rw [← abs_of_nonneg hd.2.1,abs_mul,absη,one_mul]
    have hb : l=|p.2| := by
      change σ*p.2=_
      rw [← abs_of_pos hd.1,abs_mul,absσ,one_mul]
    rw [ha,hb]
    linarith only [hd.2.2]
  have h₁ : l*(2*η*x)=p.1 := by
    change l*(2*η*(η*p.1/(2*l)))=p.1
    have he : l*(2*η*(η*p.1/(2*l)))=(η*η)*p.1 := by field_simp [hl.ne']
    simpa only [hηη,one_mul] using he
  have h₂ : l*σ=p.2 := by
    change σ*p.2*σ=_
    calc
      _ = (σ*σ)*p.2 := by ring
      _ = _ := by rw [hσσ,one_mul]
  have h₃ : l*z=C.height d := by change l*(C.height d/l)=_; field_simp [hl.ne']
  refine ⟨hl,hx,hx',Prod.ext h₁.symm h₂.symm,?_⟩
  refine (C.eq_physicalHexLift d).trans ?_
  change physicalHexLift P U D p (C.height d) =
    l • physicalHexLift P U D (centralXY η σ x) z
  simp only [physicalHexLift,centralXY,smul_add,smul_smul]
  have he : l*(2*η*x/2)=p.1/2 := by linarith only [h₁]
  rw [he,h₂,h₃]

end TruthMines.FewDistances.ThreeDistance64
