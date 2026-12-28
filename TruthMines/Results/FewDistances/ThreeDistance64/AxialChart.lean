module

public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidTilt

/-! # Linear horizontal and height coordinates for a bipyramid -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chart records the height of a displacement and its three
horizontal coefficients, whose sum is zero. -/
structure AxialChart (P : Fin 3 → E) (U D : E) where
  height : E →ₗ[ℝ] ℝ
  horizontal : Fin 3 → E →ₗ[ℝ] ℝ
  height_axis : height (U-D)=1
  height_base : ∀ i j,height (P i-P j)=0
  horizontal_sum : ∀ x,∑ i,horizontal i x=0
  reconstruct : ∀ x,x=height x • (U-D)+∑ i,horizontal i x • P i

private theorem linear_coord_at_vector {ι : Type*} [Finite ι]
    (B : AffineBasis ι ℝ E) (i : ι) (x : E) :
    (B.coord i).linear x=B.coord i x-B.coord i 0 := by
  simpa only [vsub_eq_sub,sub_zero] using (B.coord i).linear_apply_vsub x (0:E)

theorem linear_coord_sum (B : AffineBasis (Fin 4) ℝ E) (x : E) :
    ∑ i,(B.coord i).linear x=0 := by
  simp_rw [linear_coord_at_vector,Finset.sum_sub_distrib,B.sum_coord_apply_eq_one,sub_self]

theorem combination_linear_coord (B : AffineBasis (Fin 4) ℝ E) (x : E) :
    ∑ i,(B.coord i).linear x • B i=x := by
  simp_rw [linear_coord_at_vector,sub_smul,Finset.sum_sub_distrib,
    B.linear_combination_coord_eq_self,sub_zero]

/-- One affine basis on the upper apex yields a linear axial chart. -/
noncomputable def axialChartOfBasis
    {P : Fin 3 → E} {U D : E} {lam : Fin 3 → ℝ} {α β : ℝ}
    (h : BipyramidBalance P U D lam α β) (B : AffineBasis (Fin 4) ℝ E)
    (hB : ∀ i : Fin 3,B i.castSucc=P i) (hU : B (Fin.last 3)=U) :
    AxialChart P U D := by
  let l := (B.coord (Fin.last 3)).linear
  let z : E →ₗ[ℝ] ℝ := α • l
  let H : E →ₗ[ℝ] E := LinearMap.id-z.smulRight (U-D)
  have hz (x : E) : z x=α*l x := rfl
  have hH (x : E) : H x=x-z x • (U-D) := rfl
  have hP (i : Fin 3) : B.coord (Fin.last 3) (P i)=0 := by
    rw [← hB i,B.coord_apply_ne (Fin.castSucc_ne_last i).symm]
  have hlP (i j : Fin 3) : l (P i-P j)=0 := by
    change (B.coord (Fin.last 3)).linear (P i -ᵥ P j)=0
    rw [AffineMap.linear_apply_vsub,hP,hP,vsub_self]
  have hlU : l (U-P 0)=1 := by
    change (B.coord (Fin.last 3)).linear (U -ᵥ P 0)=1
    rw [AffineMap.linear_apply_vsub,hP,← hU,B.coord_apply_eq]
    change (1:ℝ)-0=1
    simp
  have hbalance : β • (U-P 0)+α • (D-P 0)=∑ i,lam i • (P i-P 0) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h.base_sum,one_smul]
    rw [← h.balance]
    calc
      _ = (β • U+α • D)-(β+α) • P 0 := by module
      _ = _ := by rw [add_comm β α,h.apex_sum,one_smul]
  have hlD : β+α*l (D-P 0)=0 := by
    have hh := congrArg (fun x : E => l x) hbalance
    simpa only [map_add,map_smul,map_sum,smul_eq_mul,hlP,hlU,mul_one,mul_zero,Finset.sum_const_zero]
      using hh
  have hza : z (U-D)=1 := by
    rw [hz,show U-D=(U-P 0)-(D-P 0) by abel,map_sub,hlU]
    linarith only [hlD,h.apex_sum]
  have hlH (x : E) : l (H x)=0 := by
    have hh : z (H x)=0 := by rw [hH,map_sub,map_smul,hza,smul_eq_mul,mul_one,sub_self]
    rw [hz] at hh
    exact (mul_eq_zero.mp hh).resolve_left h.up_pos.ne'
  let t (i : Fin 3) := (B.coord i.castSucc).linear.comp H
  refine ⟨z,t,hza,?_,?_,?_⟩
  · intro i j
    rw [hz,hlP,mul_zero]
  · intro x
    have hh := linear_coord_sum B (H x)
    rw [Fin.sum_univ_castSucc] at hh
    change (∑ i,t i x)+l (H x)=0 at hh
    simpa only [hlH,add_zero] using hh
  · intro x
    have hh := combination_linear_coord B (H x)
    rw [Fin.sum_univ_castSucc] at hh
    change (∑ i,t i x • B i.castSucc)+l (H x) • B (Fin.last 3)=H x at hh
    simp only [hB,hlH,zero_smul,add_zero] at hh
    rw [hh,hH]
    abel

/-- A tilted planar coordinate map keeps the first two base
coefficients; the third is determined by the zero-sum relation. -/
noncomputable def AxialChart.projected {P : Fin 3 → E} {U D : E}
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) : E →ₗ[ℝ] (ℝ × ℝ) :=
  (C.horizontal 0-γ 0 • C.height).prod (C.horizontal 1-γ 1 • C.height)

/-- Vanishing on the projected plane means that the displacement lies
on the selected tilt direction. -/
theorem AxialChart.difference_eq_axis_of_projected_zero
    {P : Fin 3 → E} {U D : E} (C : AxialChart P U D) (γ : Fin 3 → ℝ)
    (hγ : ∑ i,γ i=0) {x : E} (hx : C.projected γ x=0) :
    x=C.height x • tiltAxis P U D γ := by
  have h0 : C.horizontal 0 x-γ 0*C.height x=0 := congrArg Prod.fst hx
  have h1 : C.horizontal 1 x-γ 1*C.height x=0 := congrArg Prod.snd hx
  have h2 : C.horizontal 2 x-γ 2*C.height x=0 := by
    have ht := C.horizontal_sum x
    rw [Fin.sum_univ_three] at hγ ht
    have hg := congrArg (fun q : ℝ => q*C.height x) hγ
    linarith only [h0,h1,ht,hg]
  have hproj (i : Fin 3) : C.horizontal i x=γ i*C.height x := by
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
  conv_lhs => rw [C.reconstruct x]
  simp only [hproj,tiltAxis,smul_add,Finset.smul_sum,smul_smul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])

end TruthMines.FewDistances.ThreeDistance64
