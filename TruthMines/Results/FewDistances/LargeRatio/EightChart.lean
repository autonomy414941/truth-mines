module

public import TruthMines.Results.FewDistances.LargeRatio.PrismGeometry
public import TruthMines.Results.FewDistances.LargeRatio.NearCubeNorm

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWEightChart
open SWSixGeometry SWPrismGeometry SWNearCubeNorm
theorem seven_quad_chart_all_heights_equal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (o u v w : E) (x y z : Fin 3 → ℝ) (Z : ∀ k,0<z k)
    (fx fy fz : E →ₗ[ℝ] ℝ)
    (xu : fx u=1) (xv : fx v=0) (xw : fx w=0)
    (yu : fy u=0) (yv : fy v=1) (yw : fy w=0)
    (zu : fz u=0) (zv : fz v=0) (zw : fz w=1)
    (T : Fin 7 → E)
    (TB : T 0=o ∧ T 1=o+u ∧ T 2=o+v ∧ T 3=o+u+v)
    (TU : ∀ k : Fin 3,T (Fin.natAdd 4 k)=o+x k • u+y k • v+z k • w)
    (U : ∀ i j,i≠j → ‖T i-T j‖=1) :
    ∀ i j,z i=z j := by
  classical
  have Q := seven_quad_chart_has_axis_seams dim o u v w x y z Z fz zu zv zw T TB TU U
  obtain ⟨i,j,l,ij,il,jl,Q⟩ := mixed_axis_star x y z Z Q
  have equal : z i=z j ∧ z j=z l := by
    rcases Q with ⟨⟨S₁⟩,⟨S₂⟩,⟨Y⟩⟩|⟨⟨S₁⟩,⟨S₂⟩,⟨Y⟩⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := near_cube_and_height_from_axis_star dim o u v w x y z Z
        fx fz xu xv xw zu zv zw T TB TU U i j l ij il jl S₁ S₂ Y
      exact H
    · let η : Fin 7 ≃ Fin 7 := Equiv.swap 1 2
      let T' := T ∘ η
      have B' : T' 0=o ∧ T' 1=o+v ∧ T' 2=o+u ∧ T' 3=o+v+u := by
        refine ⟨TB.1,TB.2.2.1,TB.2.1,?_⟩
        change T 3=o+v+u
        rw [TB.2.2.2]
        abel
      have TUp (k : Fin 3) : T' (Fin.natAdd 4 k)=o+y k • v+x k • u+z k • w := by
        change T (Equiv.swap (1 : Fin 7) 2 (Fin.natAdd 4 k))=_
        have NE₁ : Fin.natAdd 4 k≠(1 : Fin 7) := by
          intro R
          have M := congrArg (fun a : Fin 7 => a.val) R
          simp [Fin.natAdd] at M <;> omega
        have NE₂ : Fin.natAdd 4 k≠(2 : Fin 7) := by
          intro R
          have M := congrArg (fun a : Fin 7 => a.val) R
          simp [Fin.natAdd] at M <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne NE₁ NE₂,TU]
        abel
      obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := near_cube_and_height_from_axis_star dim o v u w
        y x z Z fy fz yv yu yw zv zu zw T' B' TUp
        (fun i j ne=>U _ _ (η.injective.ne ne)) i j l ij il jl S₁ S₂ Y
      exact H
  have all : ∀ i j l : Fin 3,i≠j → i≠l → j≠l → ∀ k : Fin 3,k=i ∨ k=j ∨ k=l := by decide
  have cover := all i j l ij il jl
  have H (k) : z k=z i := by
    rcases cover k with H|H|H
    · rw [H]
    · rw [H,←equal.1]
    · rw [H,←equal.2,←equal.1]
  exact fun p q => (H p).trans (H q).symm



/-- With the eight points expressed in one near-cube chart, the last point
must complete the omitted corner. The lower layer, equal-upper-heights,
and upper-parallelogram checks are separate. -/
theorem eighth_point_completes_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (o u v w : E) (t a b c : ℝ)
    (t0 : 0≤t) (t1 : t≤1) (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) (c0 : 0≤c)
    (fx fy fz : E →ₗ[ℝ] ℝ)
    (xu : fx u=1) (xv : fx v=0) (xw : fx w=0)
    (yu : fy u=0) (yv : fy v=1) (yw : fy w=0)
    (zu : fz u=0) (zv : fz v=0) (zw : fz w=1)
    (P : Fin 8 → E)
    (PE : P=![o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w,o+a • u+b • v+c • w])
    (U : ∀ i j,i≠j → ‖P i-P j‖=1) :
    c=1 ∧ ((t=1 ∧ a=0 ∧ b=0) ∨ (t=0 ∧ a=0 ∧ b=1)) := by
  classical
  let nn : Fin 7 → Fin 8 := ![0,1,2,3,5,6,7]
  have ni : Function.Injective nn := by decide
  let Q := P ∘ nn
  have BB : Q 0=o ∧ Q 1=o+u ∧ Q 2=o+v ∧ Q 3=o+u+v := by
    dsimp [Q]
    rw [PE]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have Q5 : Q 4=o+u+w := by dsimp [Q]; rw [PE]; rfl
  have Q6 : Q 5=o+u+v+w := by dsimp [Q]; rw [PE]; rfl
  have Q7 : Q 6=o+a • u+b • v+c • w := by dsimp [Q]; rw [PE]; rfl
  have pos : 0<c := by
    by_contra! C
    have z : c=0 := le_antisymm C c0
    let k : Fin 5 → Fin 8 := ![0,1,2,3,7]
    have ki : Function.Injective k := by decide
    have H (i : Fin 5) : fz (P (k i)-o)=0 := by
      rw [map_sub,PE]
      fin_cases i <;> norm_num [k,zu,zv,zw,z,map_add,map_smul,smul_eq_mul,
          Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
    let R (i : Fin 5) : fz.ker := ⟨P (k i)-o,H i⟩
    have ru (i j : Fin 5) (ne : i≠j) : ‖R i-R j‖=1 := by
      change ‖(P (k i)-o)-(P (k j)-o)‖=1
      rw [sub_sub_sub_cancel_right]
      exact U _ _ (ki.ne ne)
    have sur : Function.Surjective fz := fun x => ⟨x • w,by simp [zw,smul_eq_mul]⟩
    have rankR : Module.finrank ℝ fz.range=1 := by
      rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self]
    have rankK : Module.finrank ℝ fz.ker≤2 := by
      have J := fz.finrank_range_add_finrank_ker
      omega
    have Y := planar_equilateral_card_le_four rankK R 1 (by norm_num) ru
    simp at Y
  let xx : Fin 3 → ℝ := ![1,1,a]
  let yy : Fin 3 → ℝ := ![0,1,b]
  let zz : Fin 3 → ℝ := ![1,1,c]
  have ZZ (k : Fin 3) : 0<zz k := by fin_cases k <;> first | exact pos | norm_num [zz]
  have top (k : Fin 3) : Q (Fin.natAdd 4 k)=o+xx k • u+yy k • v+zz k • w := by
    fin_cases k
    · simpa [xx,yy,zz] using Q5
    · simpa [xx,yy,zz] using Q6
    · exact Q7
  have Z := seven_quad_chart_all_heights_equal dim o u v w xx yy zz ZZ fx fy fz
      xu xv xw yu yv yw zu zv zw Q BB top (fun i j ne => U _ _ (ni.ne ne))
  have c1 : c=1 := Z 2 0
  refine ⟨c1,?_⟩
  let id4 : Fin 4 → Fin 8 := ![4,5,6,7]
  have idi : Function.Injective id4 := by decide
  let A := P ∘ id4
  have Ah (i : Fin 4) : fz (A i)=fz o+1 := by
    dsimp [A]
    rw [PE]
    fin_cases i <;> norm_num [A,id4,zu,zv,zw,c1,map_add,map_smul,smul_eq_mul,
        Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
  have hne : fz≠0 := by
    intro H
    rw [H,LinearMap.zero_apply] at zw
    norm_num at zw
  have par := equilateral_four_in_support_plane_parallelogram dim A
    (fun i j ne => U _ _ (idi.ne ne)) fz hne (fz o+1) Ah
  have fx0 : fx (A 0)=fx o := by dsimp [A]; rw [PE]; simp [id4,xv,xw]
  have fx1 : fx (A 1)=fx o+1 := by dsimp [A]; rw [PE]; simp [id4,xu,xw]
  have fx2 : fx (A 2)=fx o+1 := by dsimp [A]; rw [PE]; simp [id4,xu,xv,xw]
  have fx3 : fx (A 3)=fx o+a := by dsimp [A]; rw [PE]; simp [id4,xu,xv,xw,smul_eq_mul]
  have fy0 : fy (A 0)=fy o+t := by dsimp [A]; rw [PE]; simp [id4,yv,yw,smul_eq_mul]
  have fy1 : fy (A 1)=fy o := by dsimp [A]; rw [PE]; simp [id4,yu,yw]
  have fy2 : fy (A 2)=fy o+1 := by dsimp [A]; rw [PE]; simp [id4,yu,yv,yw]
  have fy3 : fy (A 3)=fy o+b := by dsimp [A]; rw [PE]; simp [id4,yu,yv,yw,smul_eq_mul]
  rcases par with H|H|H
  all_goals
    have X := congrArg fx H
    have Y := congrArg fy H
    simp only [map_add,fx0,fx1,fx2,fx3] at X
    simp only [map_add,fy0,fy1,fy2,fy3] at Y
  · exact Or.inl ⟨by linarith,by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith,by linarith⟩
  · exfalso; linarith


def cubeCorners : Set Point3 :=
  {p | (p.1=0 ∨ p.1=1) ∧ (p.2.1=0 ∨ p.2.1=1) ∧ (p.2.2=0 ∨ p.2.2=1)}

theorem cube_from_edge_endpoints (t s : ℝ)
    (H : (t=0 ∧ s=1) ∨ (t=1 ∧ s=0)) :
    sevenCorners t ∪ {(0,0,s)}=cubeCorners := by
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    apply Set.ext
    rintro ⟨x,y,z⟩
    simp only [sevenCorners,cubeCorners,Set.mem_union,Set.mem_setOf_eq,Set.mem_singleton_iff,Prod.mk.injEq]
    tauto

def nearCubeOrder : Fin 7 → Fin 7 := ![3,5,4,6,0,1,2]
theorem nearCubeOrder_bijective : Function.Bijective nearCubeOrder := by decide

/-- An eighth equilateral point added to the seven-point affine chart
completes precisely the missing cube vertex. -/
theorem eight_actual_equilateral_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 8 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (o : E) (T : Point3 →ₗ[ℝ] E) (TB : Function.Bijective T)
    (t : ℝ) (ht : 0≤t ∧ t≤1)
    (shape : Set.range (fun i : Fin 7=>P i.castSucc)=(fun x : Point3=>o+T x) '' sevenCorners t)
    (unit : ∀ p∈sevenCorners t,∀ q∈sevenCorners t,p≠q → ‖T (p-q)‖=1) :
    Set.range P=(fun x : Point3=>o+T x) '' cubeCorners := by
  classical
  let R (i : Fin 7) := P i.castSucc
  let D0 := (Fin.cases (0,0,t) corner : Fin 7 → Point3)
  let D := D0 ∘ nearCubeOrder
  have ⟨DI0,DR0⟩ := seven_corner_indexing t
  have DI : Function.Injective D := DI0.comp nearCubeOrder_bijective.1
  have DR : Set.range D=sevenCorners t := by
    rw [←DR0]
    apply Set.Subset.antisymm
    · rintro p ⟨i,rfl⟩
      exact Set.mem_range_self (nearCubeOrder i)
    · rintro p ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := nearCubeOrder_bijective.2 i
      exact Set.mem_range_self j
  have idx (p : Point3) (hp : p∈sevenCorners t) : ∃ i : Fin 7,R i=o+T p := by
    have H : o+T p∈Set.range R := by rw [shape]; exact ⟨p,hp,rfl⟩
    exact H
  have lab (i : Fin 7) : ∃ j : Fin 7,R j=o+T (D i) :=
    idx _ (DR ▸ Set.mem_range_self i)
  choose k kE using lab
  have ki : Function.Injective k := by
    intro i j E
    apply DI
    apply TB.1
    exact add_left_cancel ((kE i).symm.trans ((congrArg R E).trans (kE j)))
  let K : Fin 8 → Fin 8 :=
    Fin.lastCases (n:=7) (motive:=fun _=>Fin 8) (Fin.last 7) (fun j=>(k j).castSucc)
  have Kl : K (Fin.last 7)=Fin.last 7 := Fin.lastCases_last
  have Kc (i : Fin 7) : K i.castSucc=(k i).castSucc := Fin.lastCases_castSucc i
  have KI : Function.Injective K := by
    intro i j
    induction i using Fin.lastCases (n:=7) with
    | last =>
      induction j using Fin.lastCases (n:=7) with
      | last => intro _; rfl
      | cast j =>
        intro E
        rw [Kl,Kc] at E
        exact (Fin.castSucc_ne_last (k j) E.symm).elim
    | cast i =>
      induction j using Fin.lastCases (n:=7) with
      | last =>
        intro E
        rw [Kl,Kc] at E
        exact (Fin.castSucc_ne_last (k i) E).elim
      | cast j =>
        intro E
        rw [Kc,Kc] at E
        rw [ki (Fin.castSucc_injective 7 E)]
  let Δ := LinearEquiv.ofBijective T TB
  let p := Δ.symm (P (Fin.last 7)-o)
  have pT : T p=P (Fin.last 7)-o := Δ.apply_symm_apply _
  have near (q : Point3) (hq : q∈sevenCorners t) : ‖T (p-q)‖=1 := by
    obtain ⟨i,H⟩ := idx q hq
    have Q := U (Fin.last 7) i.castSucc (Fin.castSucc_ne_last i).symm
    change P i.castSucc=o+T q at H
    rw [H] at Q
    rw [map_sub,pT]
    convert Q using 2 <;> abel
  have outer := (seven_near_cube_axes_and_box T ht unit).2.2.2.1
  have box := coordinate_box_of_corner_diameter T outer p (fun i => (near _ (by
    change corner i∈sevenCorners t
    have r : D0 i.succ ∈ sevenCorners t := DR0 ▸ Set.mem_range_self i.succ
    exact r)).le)
  let o₀ := o+T (1,0,0)
  let u := T (0,1,0)
  let v := T (0,0,1)
  let w := -T (1,0,0)
  let a := p.2.1
  let b := p.2.2
  let c := 1-p.1
  let B := P ∘ K
  have pinv (p : Point3) : Δ.symm (T p)=p := Δ.symm_apply_apply p
  let fx : E →ₗ[ℝ] ℝ := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ×ℝ))).comp Δ.symm.toLinearMap
  let fy : E →ₗ[ℝ] ℝ := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ×ℝ))).comp Δ.symm.toLinearMap
  let fz : E →ₗ[ℝ] ℝ := -((LinearMap.fst ℝ ℝ (ℝ×ℝ)).comp Δ.symm.toLinearMap)
  have fx_T (x : Point3) : fx (T x)=x.2.1 := by change (Δ.symm (T x)).2.1=_; rw [pinv]
  have fy_T (x : Point3) : fy (T x)=x.2.2 := by change (Δ.symm (T x)).2.2=_; rw [pinv]
  have fz_T (x : Point3) : fz (T x)= -x.1 := by change -(Δ.symm (T x)).1=_; rw [pinv]
  have PB (i : Fin 7) : B i.castSucc=o+T (D i) := by
    dsimp [B]
    rw [Kc]
    exact kE i
  have P1 : B 0=o₀ := PB 0
  have P2 : B 1=o₀+u := by
    have H := PB 1
    change B 1=o+T (1,1,0) at H
    rw [H]
    dsimp [o₀,u]
    rw [add_assoc,←map_add]
    exact congrArg (fun q : Point3=>o+T q) (by ext <;> norm_num [Prod.add_def])
  have P3 : B 2=o₀+v := by
    have H := PB 2
    change B 2=o+T (1,0,1) at H
    rw [H]
    dsimp [o₀,v]
    rw [add_assoc,←map_add]
    exact congrArg (fun q : Point3=>o+T q) (by ext <;> norm_num [Prod.add_def])
  have P4 : B 3=o₀+u+v := by
    have H := PB 3
    change B 3=o+T (1,1,1) at H
    rw [H]
    dsimp [o₀,u,v]
    rw [add_assoc,add_assoc,←map_add,←map_add]
    exact congrArg (fun q : Point3=>o+T q) (by ext <;> norm_num [Prod.add_def])
  have P5 : B 4=o₀+t • v+w := by
    have H := PB 4
    change B 4=o+T (0,0,t) at H
    rw [H]
    dsimp [o₀,v,w]
    rw [←map_smul]
    rw [show t • ((0,0,1):Point3)=(0,0,t) by ext <;> simp [Prod.smul_mk,smul_eq_mul]]
    abel
  have P6 : B 5=o₀+u+w := by
    have H := PB 5
    change B 5=o+T (0,1,0) at H
    rw [H]
    dsimp [o₀,u,w]
    abel
  have P7 : B 6=o₀+u+v+w := by
    have H := PB 6
    change B 6=o+T (0,1,1) at H
    rw [H]
    dsimp [o₀,u,v,w]
    rw [show ((0,1,1):Point3)=(0,1,0)+(0,0,1) by ext <;> norm_num [Prod.add_def],map_add]
    abel
  have P8 : B 7=o₀+a • u+b • v+c • w := by
    have B7 : B 7=P (Fin.last 7) := congrArg P Kl
    rw [B7,show P (Fin.last 7)=o+T p by rw [pT]; abel]
    have Qp : p=(1,0,0)+p.2.1 • (0,1,0)+p.2.2 • (0,0,1)-(1-p.1) • (1,0,0) := by
      ext <;> simp [Prod.add_def,Prod.sub_def,Prod.smul_mk,smul_eq_mul]
    conv_lhs => rw [Qp,map_sub,map_add,map_add,map_smul,map_smul,map_smul]
    dsimp [o₀,a,b,c,u,v,w]
    rw [smul_neg]
    abel
  have E : B=![o₀,o₀+u,o₀+v,o₀+u+v,o₀+t • v+w,o₀+u+w,o₀+u+v+w,o₀+a • u+b • v+c • w] := by
    funext l
    fin_cases l
    · exact P1
    · exact P2
    · exact P3
    · exact P4
    · exact P5
    · exact P6
    · exact P7
    · exact P8
  have result := eighth_point_completes_cube dim o₀ u v w t a b c ht.1 ht.2
    box.2.1.1 box.2.1.2 box.2.2.1 box.2.2.2 (sub_nonneg.mpr box.1.2)
    fx fy fz
    (fx_T (0,1,0)) (fx_T (0,0,1)) (by simp [w,fx_T,map_neg])
    (fy_T (0,1,0)) (fy_T (0,0,1)) (by simp [w,fy_T,map_neg])
    (by simpa [u] using fz_T (0,1,0)) (by simpa [v] using fz_T (0,0,1))
    (by simp [w,fz_T,map_neg]) B E (fun i j ne => U _ _ (KI.ne ne))
  have hp0 : p.1=0 := by linarith [result.1]
  have hp1 : p.2.1=0 := result.2.elim (fun H=>H.2.1) (fun H=>H.2.1)
  have pEq : p=(0,0,p.2.2) := Prod.ext hp0 (Prod.ext hp1 rfl)
  have cEq : sevenCorners t ∪ {p}=cubeCorners := by rw [pEq]; exact cube_from_edge_endpoints t p.2.2 (result.2.elim (fun H=>Or.inr ⟨H.1,H.2.2⟩) (fun H=>Or.inl ⟨H.1,H.2.2⟩))
  have union : Set.range P=Set.range R ∪ {P (Fin.last 7)} := by
    apply Set.ext
    intro q
    constructor
    · rintro ⟨i,rfl⟩
      induction i using Fin.lastCases (n:=7) with
      | last => exact Or.inr rfl
      | cast i => exact Or.inl (Set.mem_range_self i)
    · rintro (⟨i,rfl⟩|Hj)
      · exact Set.mem_range_self i.castSucc
      · have h : q=P (Fin.last 7) := Hj
        rw [h]
        exact Set.mem_range_self _
  rw [union,shape,←cEq,Set.image_union,Set.image_singleton,pT]
  simp [add_sub_cancel_left]

end SWEightChart
end TruthMines.FewDistances.LargeRatio
