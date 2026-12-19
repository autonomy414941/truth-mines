import TruthMines.FewDistances.LargeRatio.Seven
import TruthMines.FewDistances.LargeRatio.Chart
import TruthMines.FewDistances.LargeRatio.EightChart
import TruthMines.FewDistances.LargeRatio.CubeDist
import TruthMines.FewDistances.LargeRatio.CubeNorm
namespace TruthMines.FewDistances.LargeRatio
namespace SWCube8
open SWSeven (seven_equilateral_near_cube)
open SWChart (near_cube_form_has_affine_linear_chart)
open SWEightChart (cubeCorners eight_actual_equilateral_chart)
open SWNearCubeNorm (Point3 sevenCorners seven_near_cube_axes_and_box)
open SWCubeNorm (cube_in_unit_ball_of_corner_differences)
open SWCubeDist (binaryPoint no_equal_far_point_to_cube near_cube_vertex_singleton)

def coordinateMax (p : Point3) : ℝ := max |p.1| (max |p.2.1| |p.2.2|)

theorem cube_chart_exact_sup_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (unit : ∀ p∈cubeCorners,∀ q∈cubeCorners,p≠q → ‖T (p-q)‖=1) :
    ∀ p : Point3, ‖T p‖=coordinateMax p := by
  have subset : sevenCorners 0⊆cubeCorners := by
    intro p P
    simp only [sevenCorners,Set.mem_setOf_eq] at P
    rcases P with R|R|R|R|R|R|R <;> rw [R] <;> simp [cubeCorners]
  have ⟨_,_,_,outer,_⟩ := seven_near_cube_axes_and_box T (t:=0) ⟨le_rfl,zero_le_one⟩
    (fun p pp q qp ne=>unit p (subset pp) q (subset qp) ne)
  let u := T (1,0,0)
  let v := T (0,1,0)
  let w := T (0,0,1)
  have B (x y z : ℝ) : T (x,y,z)=x • u+y • v+z • w := by
    change T (x,y,z)=x • T _+y • T _+z • T _
    rw [←map_smul,←map_smul,←map_smul,←map_add,←map_add]
    congr 1
    ext <;> simp [Prod.smul_mk,Prod.add_def,smul_eq_mul]
  have V (x y z : ℝ) (xp : x = -1 ∨ x=1) (yp : y = -1 ∨ y=1) (zp : z = -1 ∨ z=1) :
      ‖x • u+y • v+z • w‖≤1 := by
    rw [←B]
    let h (a : ℝ) := if a=1 then (1:ℝ) else 0
    let p : Point3 := (h x,h y,h z)
    let q : Point3 := (1-h x,1-h y,1-h z)
    have two (a : ℝ) : h a=0 ∨ h a=1 := by unfold h; split <;> simp
    have comp (a : ℝ) : 1-h a=0 ∨ 1-h a=1 := by rcases two a with r|r <;> simp [r]
    have D (a : ℝ) (hA : a= -1 ∨ a=1) : h a-(1-h a)=a := by
      rcases hA with rfl|rfl <;> norm_num [h]
    have eq : p-q=(x,y,z) := by
      ext
      · exact D x xp
      · exact D y yp
      · exact D z zp
    have pp : p∈cubeCorners := ⟨two x,two y,two z⟩
    have qp : q∈cubeCorners := ⟨comp x,comp y,comp z⟩
    by_cases N : p=q
    · rw [←eq,N,sub_self,map_zero,norm_zero]; norm_num
    · rw [←eq,unit _ pp _ qp N]
  have one (p : Point3) (A : |p.1|≤1) (B' : |p.2.1|≤1) (C : |p.2.2|≤1) : ‖T p‖≤1 := by
    rcases p with ⟨x,y,z⟩
    rw [B]
    exact cube_in_unit_ball_of_corner_differences u v w V x y z A B' C
  intro p
  let M := coordinateMax p
  have X : |p.1|≤M := le_max_left _ _
  have Y : |p.2.1|≤M := (le_max_left _ _).trans (le_max_right _ _)
  have Z : |p.2.2|≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0≤M := (abs_nonneg _).trans X
  apply le_antisymm
  · change ‖T p‖≤M
    by_cases eq : M=0
    · have p0 : p=0 := by
        ext
        · exact abs_eq_zero.mp (le_antisymm (X.trans_eq eq) (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (Y.trans_eq eq) (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (Z.trans_eq eq) (abs_nonneg _))
      simp [p0,eq]
    have mp : 0<M := lt_of_le_of_ne hM (Ne.symm eq)
    have bound (x : ℝ) (H : |x|≤M) : |M⁻¹*x|≤1 := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hM)]
      exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hM)).trans_eq (inv_mul_cancel₀ eq)
    have G := one (M⁻¹ • p) (bound _ X) (bound _ Y) (bound _ Z)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hM)] at G
    rwa [←div_eq_inv_mul,div_le_one mp] at G
  · exact max_le (outer p).1 (max_le (outer p).2.1 (outer p).2.2)

#print axioms cube_chart_exact_sup_norm

theorem eight_equilateral_cube_and_sup_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 8 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1) :
    ∃ o : E, ∃ T : Point3 →ₗ[ℝ] E, Function.Bijective T ∧
      Set.range P=(fun p : Point3=>o+T p) '' cubeCorners ∧
      ∀ p : Point3,‖T p‖=coordinateMax p := by
  let R (i : Fin 7) := P i.castSucc
  have V (i j) (ne : i≠j) : ‖R i-R j‖=1 := U _ _ ((Fin.castSucc_injective _).ne ne)
  obtain ⟨o,u,v,w,t,lo,hi,H⟩ := seven_equilateral_near_cube dim R V
  obtain ⟨T,B,shape,unit⟩ := near_cube_form_has_affine_linear_chart dim R V o u v w t H
  have Pshape := eight_actual_equilateral_chart dim P U (o+w) T B t ⟨lo,hi⟩ shape unit
  refine ⟨o+w,T,B,Pshape,cube_chart_exact_sup_norm T ?_⟩
  intro p hp q hq ne
  obtain ⟨i,I⟩ : o+w+T p∈Set.range P := by rw [Pshape]; exact ⟨p,hp,rfl⟩
  obtain ⟨j,J⟩ : o+w+T q∈Set.range P := by rw [Pshape]; exact ⟨q,hq,rfl⟩
  have ij : i≠j := by
    intro eq
    apply ne
    apply B.1
    exact add_left_cancel (I.symm.trans ((congrArg P eq).trans J))
  have H := U i j ij
  rw [I,J] at H
  rw [map_sub]
  convert H using 2 <;> abel

/-- The max has a winning coordinate and dominates all coordinates. -/
theorem coordinateMax_properties (p : Point3) :
    (∀ i : Fin 3, |(![p.1,p.2.1,p.2.2] : Fin 3 → ℝ) i|≤coordinateMax p) ∧
    (∃ i : Fin 3, |(![p.1,p.2.1,p.2.2] : Fin 3 → ℝ) i|=coordinateMax p) := by
  constructor
  · intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · rcases le_total (max |p.2.1| |p.2.2|) |p.1| with H|H
    · exact ⟨0,(max_eq_left H).symm⟩
    · rcases le_total |p.2.2| |p.2.1| with J|J
      · exact ⟨1,(max_eq_left J).symm.trans (max_eq_right H).symm⟩
      · exact ⟨2,(max_eq_right J).symm.trans (max_eq_right H).symm⟩

def cornerTuple (b : Fin 3 → Bool) : Point3 :=
  (binaryPoint b 0,binaryPoint b 1,binaryPoint b 2)

theorem cornerTuple_mem (b : Fin 3 → Bool) : cornerTuple b∈cubeCorners := by
  have E (i : Fin 3) : binaryPoint b i=0 ∨ binaryPoint b i=1 := by
    unfold binaryPoint
    split <;> simp
  exact ⟨E 0,E 1,E 2⟩

theorem no_equal_far_to_cube_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Point3 →ₗ[ℝ] E)
    (sup : ∀ p : Point3,‖T p‖=coordinateMax p) (x : Point3)
    (R : ℝ) (hR : 1/2<R) (eq : ∀ p∈cubeCorners,‖T (x-p)‖=R) : False := by
  let v : Fin 3 → ℝ := ![x.1,x.2.1,x.2.2]
  apply no_equal_far_point_to_cube v R hR
  · intro b i
    let p := cornerTuple b
    have H := (coordinateMax_properties (x-p)).1 i
    rw [←sup,eq _ (cornerTuple_mem b)] at H
    fin_cases i <;> exact H
  · intro b
    let p := cornerTuple b
    obtain ⟨i,H⟩ := (coordinateMax_properties (x-p)).2
    rw [←sup,eq _ (cornerTuple_mem b)] at H
    refine ⟨i,?_⟩
    fin_cases i <;> exact H

theorem three_dimensional_equilateral_card_le_eight
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (dim : Module.finrank ℝ E=3) (A : I → E)
    (U : ∀ i j,i≠j → ‖A i-A j‖=1) :
    Fintype.card I≤8 := by
  classical
  by_contra! big
  let e : Fin 9 → I := (Fintype.equivFin I).symm ∘ Fin.castLE big
  have ei : Function.Injective e := (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective big)
  let P (i : Fin 8) := A (e i.castSucc)
  obtain ⟨o,T,TB,H,sup⟩ := eight_equilateral_cube_and_sup_norm dim P
    (fun i j ne => U _ _ (ei.ne ((Fin.castSucc_injective _).ne ne)))
  let y := A (e (Fin.last 8))
  obtain ⟨x,X⟩ := TB.2 (y-o)
  apply no_equal_far_to_cube_chart T sup x 1 (by norm_num)
  intro p hp
  obtain ⟨i,J⟩ : o+T p∈Set.range P := by rw [H]; exact ⟨p,hp,rfl⟩
  have K := U (e (Fin.last 8)) (e i.castSucc) (ei.ne (Fin.castSucc_ne_last i).symm)
  change ‖y-P i‖=1 at K
  rw [J] at K
  rw [map_sub,X]
  convert K using 2 <;> abel

#print axioms eight_equilateral_cube_and_sup_norm
#print axioms three_dimensional_equilateral_card_le_eight

def flatTuple (p : Point3) : Fin 3 → ℝ := ![p.1,p.2.1,p.2.2]
theorem flatTuple_injective : Function.Injective flatTuple := by
  intro p q H
  exact Prod.ext (congrFun H 0) (Prod.ext (congrFun H 1) (congrFun H 2))
theorem flatTuple_sub (a b : Point3) (i : Fin 3) :
    flatTuple (a-b) i=flatTuple a i-flatTuple b i := by
  fin_cases i <;> rfl
theorem flatTuple_corner (b : Fin 3 → Bool) (i : Fin 3) :
    flatTuple (cornerTuple b) i=binaryPoint b i := by
  fin_cases i <;> rfl

theorem eight_long_classes_are_singletons
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 8→Type*) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
    (rep : ∀ i,I i) (r : ℝ) (rp : 0<r) (rs : r<1)
    (short : ∀ i p q,p≠q → ‖X i p-X i q‖=r)
    (long : ∀ i j,i≠j → ∀ p q,‖X i p-X j q‖=1) :
    ∑ i,Fintype.card (I i)=8 := by
  classical
  let P (i : Fin 8) := X i (rep i)
  obtain ⟨o,T,TB,shape,sup⟩ := eight_equilateral_cube_and_sup_norm dim P
    (fun i j ne=>long i j ne _ _)
  let L := (LinearEquiv.ofBijective T TB).symm
  let coord (x : E) := L (x-o)
  have Co (x) : T (coord x)=x-o := (LinearEquiv.ofBijective T TB).apply_symm_apply _
  have Di (x y) : ‖T (coord x-coord y)‖=‖x-y‖ := by
    rw [map_sub,Co,Co,sub_sub_sub_cancel_right]
  have single (i) (p : I i) : p=rep i := by
    by_contra N
    let y := coord (P i)
    let a := coord (X i p)
    have yc : y∈cubeCorners := by
      have Q : P i∈Set.range P := Set.mem_range_self i
      rw [shape] at Q
      obtain ⟨q,qm,E⟩ := Q
      have eq : y=q := by apply TB.1; rw [Co,←E,add_sub_cancel_left]
      rwa [eq]
    let b (k : Fin 3) : Bool := decide (flatTuple y k=1)
    have Y (k) : flatTuple y k=binaryPoint b k := by
      have Y₀ : flatTuple y k=0 ∨ flatTuple y k=1 := by
        fin_cases k
        · exact yc.1
        · exact yc.2.1
        · exact yc.2.2
      rcases Y₀ with A|A <;> simp [binaryPoint,b,A]
    have close (k) : |flatTuple a k-binaryPoint b k|<1 := by
      rw [←Y,←flatTuple_sub]
      have P := (coordinateMax_properties (a-y)).1 k
      change |flatTuple (a-y) k|≤coordinateMax (a-y) at P
      rw [←sup,Di,short _ _ _ N] at P
      exact P.trans_lt rs
    have neighbor (k : Fin 3) : ∃ j, |flatTuple a j-binaryPoint (Function.update b k (!b k)) j|=1 := by
      let b' := Function.update b k (!b k)
      let q := cornerTuple b'
      have Q : o+T q∈Set.range P := by rw [shape];exact ⟨q,cornerTuple_mem _,rfl⟩
      obtain ⟨j,J⟩ := Q
      have xj : coord (P j)=q := by
        apply TB.1
        rw [Co,J,add_sub_cancel_left]
      have ij : i≠j := by
        intro e
        have Z : y=q := by rw [←xj]; exact congrArg (coord ∘ P) e
        have H := congrArg (fun p=>flatTuple p k) Z
        rw [Y,show flatTuple q k=binaryPoint b' k from flatTuple_corner _ _,
          binaryPoint,binaryPoint,show b' k= !b k by unfold b'; exact Function.update_self _ _ _] at H
        cases E : b k <;> norm_num [E] at H
      have F := (coordinateMax_properties (a-q)).2
      rw [←sup,←xj,Di,long _ _ ij p (rep j)] at F
      rw [xj] at F
      obtain ⟨j,G⟩ := F
      change |flatTuple (a-q) j|=1 at G
      exact ⟨j,by rwa [flatTuple_sub,flatTuple_corner] at G⟩
    have A := near_cube_vertex_singleton (flatTuple a) b close neighbor
    have E : a=y := flatTuple_injective (funext fun i => (A i).trans (Y i).symm)
    have V := Di (X i p) (P i)
    change ‖T (a-y)‖=‖X i p-P i‖ at V
    rw [E,sub_self,map_zero,norm_zero,short _ _ _ N] at V
    linarith
  have one (i) : Fintype.card (I i)=1 := by
    let iso : I i ≃ Unit :=
      { toFun:=fun _=>()
        invFun:=fun _=>rep i
        left_inv:=fun p=>(single i p).symm
        right_inv:=fun p=>by cases p;rfl }
    exact (Fintype.card_congr iso).trans (by decide)
  simp [one]

#print axioms eight_long_classes_are_singletons

end SWCube8
end TruthMines.FewDistances.LargeRatio
