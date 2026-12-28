module

public import TruthMines.Results.FewDistances.LargeRatio.SixGeometry

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWPrismGeometry
open SWSixGeometry
/-- A six-point set centrally paired around one point cannot have four
vertices at a strict minimum and only two above. -/
theorem six_no_reflection_with_four_min
    {E : Type*} [AddCommGroup E] [Module ℝ E] (R : Fin 6 → E)
    (inj : Function.Injective R)
    (f : E →ₗ[ℝ] ℝ) (m : ℝ)
    (T : Finset (Fin 6)) (C : T.card=4)
    (a : ∀ i∈T,f (R i)=m) (b : ∀ i∉T,m<f (R i)) :
    ¬ (∃ α β : Fin 3 → Fin 6, Function.Injective α ∧ Function.Injective β ∧
      (∀ i j, α i≠β j) ∧ ∃ c : E, ∀ i,R (α i)+R (β i)=c) := by
  classical
  rintro ⟨α,β,ai,bi,mix,c,pair⟩
  let k (v : Bool × Fin 3) := if v.1 then α v.2 else β v.2
  have Ki : Function.Injective k := by
    rintro ⟨s,i⟩ ⟨t,j⟩ E
    cases s <;> cases t
    · have H : i=j := bi E; cases H; rfl
    · exact (mix j i E.symm).elim
    · exact (mix i j E).elim
    · have H : i=j := ai E; cases H; rfl
  have Ks : Function.Surjective k := by
    apply ((Fintype.bijective_iff_injective_and_card k).mpr ⟨Ki,by decide⟩).2
  let e := Equiv.ofBijective k ⟨Ki,Ks⟩
  let j (i : Fin 6) := k (!(e.symm i).1,(e.symm i).2)
  have JR (i : Fin 6) : R i+R (j i)=c := by
    obtain ⟨⟨s,x⟩,rfl⟩ := Ks i
    have eq : e.symm (k (s,x))=(s,x) := e.symm_apply_apply _
    unfold j
    rw [eq]
    cases s
    · exact (add_comm _ _).trans (pair x)
    · exact pair x
  have ji : Function.Injective j := by
    intro p q eq
    apply inj
    have Dp := JR p
    have Dq := JR q
    rw [eq] at Dp
    exact add_right_cancel (Dp.trans Dq.symm)
  have oth (i : Fin 6) : m≤f (R i) := by
    by_cases M : i∈T
    · rw [a _ M]
    · exact (b _ M).le
  have C' : (Tᶜ).card=2 := by rw [Finset.card_compl,Fintype.card_fin,C]
  have pC : (Tᶜ).Nonempty := Finset.card_pos.mp (by rw [C']; decide)
  obtain ⟨p,P⟩ := pC
  have fc : 2*m<f c := by
    have H := congrArg f (JR p)
    rw [map_add] at H
    linarith [b p (Finset.mem_compl.mp P),oth (j p)]
  have out (i : Fin 6) (hi : i∈T) : j i∈Tᶜ := by
    apply Finset.mem_compl.mpr
    intro h
    have H := congrArg f (JR i)
    rw [map_add,a i hi,a (j i) h] at H
    linarith
  have wrong : T.card≤(Tᶜ).card := by
    apply Finset.card_le_card_of_injOn j
    · exact out
    · exact ji.injOn
  omega

structure AxisSeam (x z : Fin 3 → ℝ) (i j : Fin 3) where
  k : ℝ
  low : ∀ l, 0≤x l+k*z l
  high : ∀ l,x l+k*z l≤1
  edges : (x i+k*z i=0 ∧ x j+k*z j=1) ∨ (x i+k*z i=1 ∧ x j+k*z j=0)

theorem AxisSeam.parameter_unique {x z : Fin 3 → ℝ} {i j : Fin 3}
    (Z : ∀ l,0<z l) (s : AxisSeam x z i j) (k : ℝ)
    (K : ∀ l,0≤x l+k*z l ∧ x l+k*z l≤1) : s.k=k := by
  rcases s.edges with ⟨L,R⟩|⟨L,R⟩
  · have H : s.k≤k := (mul_le_mul_iff_left₀ (Z i)).mp (by linarith [(K i).1])
    have J : k≤s.k := (mul_le_mul_iff_left₀ (Z j)).mp (by linarith [(K j).2])
    exact le_antisymm H J
  · have H : k≤s.k := (mul_le_mul_iff_left₀ (Z i)).mp (by linarith [(K i).2])
    have J : s.k≤k := (mul_le_mul_iff_left₀ (Z j)).mp (by linarith [(K j).1])
    exact le_antisymm J H

theorem AxisSeam.same_star_opposite_layer
    {x z : Fin 3 → ℝ} {i j l : Fin 3} (Z : ∀ k,0<z k)
    (s : AxisSeam x z i j) (t : AxisSeam x z i l) :
    x j+s.k*z j=x l+s.k*z l ∧ x j+s.k*z j=1-(x i+s.k*z i) := by
  have eq := s.parameter_unique Z t.k (fun a=>⟨t.low a,t.high a⟩)
  have tE := t.edges
  rw [←eq] at tE
  rcases s.edges with ⟨A,B⟩|⟨A,B⟩ <;>
    rcases tE with ⟨C,D⟩|⟨C,D⟩ <;> constructor <;> linarith

theorem AxisSeam.cannot_close_star
    {x z : Fin 3 → ℝ} {i j l : Fin 3} (Z : ∀ k,0<z k)
    (s : AxisSeam x z i j) (t : AxisSeam x z i l) :
    IsEmpty (AxisSeam x z j l) := by
  constructor
  intro q
  have eq := s.parameter_unique Z q.k (fun a => ⟨q.low a,q.high a⟩)
  have M := (s.same_star_opposite_layer Z t).1
  have E := q.edges
  rw [←eq] at E
  rcases E with ⟨A,B⟩|⟨A,B⟩ <;> linarith

/-- A two-level linear cut of a parallelogram, not constant on it, must
split it along a pair of opposite sides. The affine function is normalized
to one of x, 1-x, y, 1-y on the base plane. -/
theorem quadrilateral_two_level_axis
    (u v b : ℝ)
    (a : b=0 ∨ b=1) (c : u+b=0 ∨ u+b=1)
    (d : v+b=0 ∨ v+b=1) (e : u+v+b=0 ∨ u+v+b=1)
    (ne : u≠0 ∨ v≠0) :
    (u=1 ∧ v=0 ∧ b=0) ∨ (u= -1 ∧ v=0 ∧ b=1) ∨
    (u=0 ∧ v=1 ∧ b=0) ∨ (u=0 ∧ v= -1 ∧ b=1) := by
  rcases a with a|a <;> rcases c with c|c <;> rcases d with d|d <;> rcases e with e|e
  all_goals first
  | exfalso; linarith
  | exfalso; rcases ne with n|n <;> apply n <;> linarith
  | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith,by linarith,by linarith⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by linarith⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith,by linarith⟩))

/-- Translate the level equations of a supported 3+3 cut into axis seam
data for a quadrilateral base and two marked vertices above it. -/
theorem seam_from_supported_two_lines
    (x y z : Fin 3 → ℝ) (i j : Fin 3) (u v w b : ℝ)
    (a : b=0 ∨ b=1) (c : u+b=0 ∨ u+b=1)
    (d : v+b=0 ∨ v+b=1) (e : u+v+b=0 ∨ u+v+b=1)
    (ne : u≠0 ∨ v≠0)
    (R : ∀ k, 0≤u*x k+v*y k+w*z k+b ∧ u*x k+v*y k+w*z k+b≤1)
    (opp : (u*x i+v*y i+w*z i+b=0 ∧ u*x j+v*y j+w*z j+b=1) ∨
      (u*x i+v*y i+w*z i+b=1 ∧ u*x j+v*y j+w*z j+b=0)) :
    Nonempty (AxisSeam x z i j) ∨ Nonempty (AxisSeam y z i j) := by
  rcases quadrilateral_two_level_axis u v b a c d e ne with H|H|H|H
  · rcases H with ⟨rfl,rfl,rfl⟩
    left
    refine ⟨⟨w,?_,?_,?_⟩⟩
    · intro k
      linarith [(R k).1]
    · intro k
      linarith [(R k).2]
    · rcases opp with ⟨Lr,Rr⟩|⟨Lr,Rr⟩
      · exact Or.inl ⟨by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
  · rcases H with ⟨rfl,rfl,rfl⟩
    left
    refine ⟨⟨-w,?_,?_,?_⟩⟩
    · intro k
      linarith [(R k).2]
    · intro k
      linarith [(R k).1]
    · rcases opp with ⟨Lr,Rr⟩|⟨Lr,Rr⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
      · exact Or.inl ⟨by linarith,by linarith⟩
  · rcases H with ⟨rfl,rfl,rfl⟩
    right
    refine ⟨⟨w,?_,?_,?_⟩⟩
    · intro k
      linarith [(R k).1]
    · intro k
      linarith [(R k).2]
    · rcases opp with ⟨Lr,Rr⟩|⟨Lr,Rr⟩
      · exact Or.inl ⟨by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
  · rcases H with ⟨rfl,rfl,rfl⟩
    right
    refine ⟨⟨-w,?_,?_,?_⟩⟩
    · intro k
      linarith [(R k).2]
    · intro k
      linarith [(R k).1]
    · rcases opp with ⟨Lr,Rr⟩|⟨Lr,Rr⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
      · exact Or.inl ⟨by linarith,by linarith⟩

def AxisSeam.reverse {x z : Fin 3 → ℝ} {i j : Fin 3} (s : AxisSeam x z i j) :
    AxisSeam x z j i :=
  ⟨s.k,s.low,s.high,s.edges.elim (fun h => Or.inr ⟨h.2,h.1⟩)
    (fun h => Or.inl ⟨h.2,h.1⟩)⟩

/-- The triangle of upper vertices uses two axis seams incident to some
vertex and the other axis on the last edge. -/
theorem mixed_axis_star
    (x y z : Fin 3 → ℝ) (Z : ∀ l,0<z l)
    (pairs : ∀ i j,i≠j → Nonempty (AxisSeam x z i j) ∨ Nonempty (AxisSeam y z i j)) :
    ∃ i j l : Fin 3, i≠j ∧ i≠l ∧ j≠l ∧
      ((Nonempty (AxisSeam x z i j) ∧ Nonempty (AxisSeam x z i l) ∧ Nonempty (AxisSeam y z j l)) ∨
       (Nonempty (AxisSeam y z i j) ∧ Nonempty (AxisSeam y z i l) ∧ Nonempty (AxisSeam x z j l))) := by
  rcases pairs 0 1 (by decide) with A|A <;>
    rcases pairs 0 2 (by decide) with B|B <;>
    rcases pairs 1 2 (by decide) with C|C
  all_goals
    obtain ⟨A⟩ := A
    obtain ⟨B⟩ := B
    obtain ⟨C⟩ := C
  · exact ((A.cannot_close_star Z B).false C).elim
  · exact ⟨0,1,2,by decide,by decide,by decide,Or.inl ⟨⟨A⟩,⟨B⟩,⟨C⟩⟩⟩
  · exact ⟨1,0,2,by decide,by decide,by decide,Or.inl ⟨⟨A.reverse⟩,⟨C⟩,⟨B⟩⟩⟩
  · exact ⟨2,0,1,by decide,by decide,by decide,Or.inr ⟨⟨B.reverse⟩,⟨C.reverse⟩,⟨A⟩⟩⟩
  · exact ⟨2,0,1,by decide,by decide,by decide,Or.inl ⟨⟨B.reverse⟩,⟨C.reverse⟩,⟨A⟩⟩⟩
  · exact ⟨1,0,2,by decide,by decide,by decide,Or.inr ⟨⟨A.reverse⟩,⟨C⟩,⟨B⟩⟩⟩
  · exact ⟨0,1,2,by decide,by decide,by decide,Or.inr ⟨⟨A⟩,⟨B⟩,⟨C⟩⟩⟩
  · exact ((A.cannot_close_star Z B).false C).elim


theorem six_mask_not_constant_base :
    ∀ e : Fin 6 → Bool, (Finset.univ.filter fun i => e i=true).card=3 →
    ¬ (e 0=e 1 ∧ e 0=e 2 ∧ e 0=e 3) := by decide

theorem six_mask_two_upper_opposite :
    ∀ e : Fin 6 → Bool, (Finset.univ.filter fun i => e i=true).card=3 →
    ((e 0=e 1 ∧ e 2=e 3 ∧ e 0≠e 2) ∨ (e 0=e 2 ∧ e 1=e 3 ∧ e 0≠e 1)) →
    e 4≠e 5 := by decide


/-- An arbitrary quadrilateral-base chart of seven equilateral points
already supplies horizontal axis seams for every pair of upper vertices. -/
theorem seven_quad_chart_has_axis_seams
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (o u v w : E) (x y z : Fin 3 → ℝ) (Z : ∀ i,0<z i)
    (h : E →ₗ[ℝ] ℝ) (hu : h u=0) (hv : h v=0) (hw : h w=1)
    (T : Fin 7 → E)
    (TB : T 0=o ∧ T 1=o+u ∧ T 2=o+v ∧ T 3=o+u+v)
    (TU : ∀ k : Fin 3,T (Fin.natAdd 4 k)=o+x k • u+y k • v+z k • w)
    (U : ∀ i j,i≠j → ‖T i-T j‖=1) :
    ∀ i j,i≠j → Nonempty (AxisSeam x z i j) ∨ Nonempty (AxisSeam y z i j) := by
  classical
  intro i j ij
  let k : Fin 6 → Fin 7 := ![0,1,2,3,Fin.natAdd 4 i,Fin.natAdd 4 j]
  have ki : Function.Injective k := by
    intro a b K
    have H := congrArg (fun s : Fin 7 => s.val) K
    have iv := i.isLt
    have jv := j.isLt
    have nv : i.val≠j.val := fun E => ij (Fin.ext E)
    fin_cases a <;> fin_cases b <;> first | rfl | (change _ at H; simp [k,Fin.natAdd] at H <;> omega)
  let R := T ∘ k
  have rU (a b) (ne : a≠b) : ‖R a-R b‖=1 := U _ _ (ki.ne ne)
  have rInj : Function.Injective R := by
    intro a b he
    by_contra ne
    simpa [he] using rU a b ne
  let Q : Finset (Fin 6) := {0,1,2,3}
  have q0 : ∀ a∈Q,h (R a)=h o := by
    intro a A
    fin_cases a <;> simp [Q,k,R,TB,hu,hv] at A ⊢
  have q1 : ∀ a∉Q,h o<h (R a) := by
    intro a A
    fin_cases a <;> simp [Q,k,R,TU,hu,hv,hw,smul_eq_mul] at A ⊢
    · exact Z i
    · exact Z j
  rcases six_equilateral_support_or_octa dim R rU with ⟨S,SC,f,b,B,bd⟩ | refl
  swap
  · exact (six_no_reflection_with_four_min R rInj h (h o) Q (by decide) q0 q1 refl).elim
  let e (a : Fin 6) : Bool := decide (a∈S)
  have ec : (Finset.univ.filter fun a => e a=true).card=3 := by simpa [e] using SC
  let a := f u
  let c := f v
  let d := f w
  let q := f o+b
  have eH (l : Fin 6) : f (R l)+b=if e l then 1 else 0 := by simpa [e] using B l
  let s (l : Fin 7) := f (T l)+b
  have zeroOne (l : Fin 6) : s (k l)=0 ∨ s (k l)=1 := by
    have H := eH l
    change s (k l)=(if e l then 1 else 0) at H
    rw [H]
    split <;> simp
  have S0 : s 0=q := congrArg (fun a => f a+b) TB.1
  have S1 : s 1=a+q := by dsimp [s,a,q]; rw [TB.2.1,map_add]; ring
  have S2 : s 2=c+q := by dsimp [s,c,q]; rw [TB.2.2.1,map_add]; ring
  have S3 : s 3=a+c+q := by dsimp [s,a,c,q]; rw [TB.2.2.2,map_add,map_add]; ring
  have SU (l : Fin 3) : s (Fin.natAdd 4 l)=a*x l+c*y l+d*z l+q := by
    dsimp [s,a,c,d,q]
    rw [TU,map_add,map_add,map_add,map_smul,map_smul,map_smul]
    change f o+x l*f u+y l*f v+z l*f w+b=_
    ring
  have B0 := zeroOne 0
  have B1 := zeroOne 1
  have B2 := zeroOne 2
  have B3 := zeroOne 3
  change s 0=0 ∨ s 0=1 at B0
  change s 1=0 ∨ s 1=1 at B1
  change s 2=0 ∨ s 2=1 at B2
  change s 3=0 ∨ s 3=1 at B3
  rw [S0] at B0
  rw [S1] at B1
  rw [S2] at B2
  rw [S3] at B3
  have truth (l m : Fin 6) :
      e l=e m ↔ s (k l)=s (k m) := by
    have Hl := eH l
    have Hm := eH m
    change s (k l)=(if e l then 1 else 0) at Hl
    change s (k m)=(if e m then 1 else 0) at Hm
    rw [Hl,Hm]
    cases e l <;> cases e m <;> norm_num
  have n : a≠0 ∨ c≠0 := by
    by_contra! H
    apply six_mask_not_constant_base e ec
    refine ⟨(truth 0 1).2 ?_,(truth 0 2).2 ?_,(truth 0 3).2 ?_⟩
    · change s 0=s 1
      rw [S0,S1,H.1,zero_add]
    · change s 0=s 2
      rw [S0,S2,H.2,zero_add]
    · change s 0=s 3
      rw [S0,S3,H.1,H.2,zero_add,zero_add]
  have pat : ((e 0=e 1 ∧ e 2=e 3 ∧ e 0≠e 2) ∨ (e 0=e 2 ∧ e 1=e 3 ∧ e 0≠e 1)) := by
    simp_rw [ne_eq,truth]
    change (s 0=s 1 ∧ s 2=s 3 ∧ s 0≠s 2) ∨ (s 0=s 2 ∧ s 1=s 3 ∧ s 0≠s 1)
    rw [S0,S1,S2,S3]
    rcases quadrilateral_two_level_axis a c q B0 B1 B2 B3 n with H|H|H|H <;> rcases H with ⟨X,Y,W⟩ <;> norm_num [X,Y,W]
  have posOpp : (s (k 4)=0 ∧ s (k 5)=1) ∨ (s (k 4)=1 ∧ s (k 5)=0) := by
    have N := mt (truth 4 5).mpr (six_mask_two_upper_opposite e ec pat)
    rcases zeroOne 4 with A|A <;> rcases zeroOne 5 with B|B
    · exact (N (A.trans B.symm)).elim
    · exact Or.inl ⟨A,B⟩
    · exact Or.inr ⟨A,B⟩
    · exact (N (A.trans B.symm)).elim
  change (s (Fin.natAdd 4 i)=0 ∧ s (Fin.natAdd 4 j)=1) ∨ (s (Fin.natAdd 4 i)=1 ∧ s (Fin.natAdd 4 j)=0) at posOpp
  rw [SU,SU] at posOpp
  obtain ⟨lo,hlo⟩ : ∃ l : Fin 7,s l=0 := by
    rcases zeroOne 0 with A|A
    · exact ⟨k 0,A⟩
    rcases zeroOne 1 with B|B
    · exact ⟨k 1,B⟩
    rcases zeroOne 2 with C|C
    · exact ⟨k 2,C⟩
    · have N := six_mask_not_constant_base e ec
      rcases zeroOne 3 with D|D
      · exact ⟨k 3,D⟩
      exact (N ⟨(truth 0 1).mpr (A.trans B.symm),(truth 0 2).mpr (A.trans C.symm),(truth 0 3).mpr (A.trans D.symm)⟩).elim
  obtain ⟨hi,hhi⟩ : ∃ l : Fin 7,s l=1 := by
    rcases zeroOne 0 with A|A
    swap
    · exact ⟨k 0,A⟩
    rcases zeroOne 1 with B|B
    swap
    · exact ⟨k 1,B⟩
    rcases zeroOne 2 with C|C
    swap
    · exact ⟨k 2,C⟩
    rcases zeroOne 3 with D|D
    swap
    · exact ⟨k 3,D⟩
    exact (six_mask_not_constant_base e ec ⟨(truth 0 1).mpr (A.trans B.symm),(truth 0 2).mpr (A.trans C.symm),(truth 0 3).mpr (A.trans D.symm)⟩).elim
  have RS (l : Fin 7) : 0≤s l ∧ s l≤1 := by
    have W (i j : Fin 7) : f (T i-T j)≤1 := by
      by_cases E : i=j
      · simp [E]
      · exact (le_abs_self _).trans ((bd _).trans (U _ _ E).le)
    have M := W hi l
    have N := W l lo
    rw [map_sub] at M N
    dsimp [s] at hlo hhi ⊢
    exact ⟨by linarith,by linarith⟩
  exact seam_from_supported_two_lines x y z i j a c d q B0 B1 B2 B3 n
    (fun k => by rw [←SU]; exact RS _) posOpp


theorem planar_sign_masks :
    ∀ e : Fin 4 → Bool, (Finset.univ.filter fun i => e i=true).card=2 →
    e=![true,true,false,false] ∨ e=![false,false,true,true] ∨
    e=![true,false,true,false] ∨ e=![false,true,false,true] ∨
    e=![true,false,false,true] ∨ e=![false,true,true,false] := by decide

theorem equilateral_four_affine_dependence_parallelogram
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin 4 → E) (L : ∀ i j,i≠j → ‖P i-P j‖=1)
    (w : Fin 4 → ℝ) (sw : ∑ i,w i=0) (mw : ∑ i,w i • P i=0)
    (nz : ∃ i,w i≠0) :
    (P 0+P 1=P 2+P 3) ∨ (P 0+P 2=P 1+P 3) ∨ (P 0+P 3=P 1+P 2) := by
  classical
  let A := positiveIndices w
  let B := negativeIndices w
  have O := equilateral_affine_opposite_weight_bound P w sw mw L
  have ⟨Ab,Bb⟩ := affine_sign_has_two_each w sw nz O
  change 2≤A.card at Ab
  change 2≤B.card at Bb
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hp hn
    simp [A,B,positiveIndices,negativeIndices] at hp hn
    linarith
  have unionCard := Finset.card_union_of_disjoint disj
  have UC : (A∪B).card≤4 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have A2 : A.card=2 := by omega
  have B2 : B.card=2 := by omega
  have all : A∪B=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin,unionCard,A2,B2]
  have pa (i) (hi : i∈A) : 0<w i := by simpa [A,positiveIndices] using hi
  have nb (i) (hi : i∈B) : w i<0 := by simpa [B,negativeIndices] using hi
  have magn (i j) (hi : i∈A) (hj : j∈B) : w j= -w i := by
    have S1 : (if 0<w i then positiveIndices w else negativeIndices w).card=2 := by rw [if_pos (pa _ hi)]; exact A2
    have S2 : (if 0<w j then positiveIndices w else negativeIndices w).card=2 := by rw [if_neg (nb _ hj).not_gt]; exact B2
    have h1 := affine_sign_two_side_dominates w sw O i j (pa _ hi).ne' (nb _ hj).ne S1
      (by simp [(pa _ hi),(nb _ hj).not_gt])
    have h2 := affine_sign_two_side_dominates w sw O j i (nb _ hj).ne (pa _ hi).ne' S2
      (by simp [(pa _ hi),(nb _ hj).not_gt])
    rw [abs_of_pos (pa _ hi),abs_of_neg (nb _ hj)] at h1 h2
    linarith
  obtain ⟨i,iA⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,jB⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  let s := w i
  have sp : 0<s := pa _ iA
  let e (k : Fin 4) : Bool := decide (k∈A)
  have eC : (Finset.univ.filter fun k => e k=true).card=2 := by simpa [e] using A2
  have formula (k) : w k=if e k then s else -s := by
    by_cases kA : k∈A
    · have h1 := magn i j iA jB
      have h2 := magn k j kA jB
      simp [e,kA]
      change w k=w i
      linarith
    · have ku := Finset.mem_union.mp (show k∈A∪B by rw [all];simp)
      simpa [e,kA,s] using magn i k iA (ku.resolve_left kA)
  have eq := planar_sign_masks e eC
  rw [Fin.sum_univ_four] at mw
  rw [formula 0,formula 1,formula 2,formula 3] at mw
  have Q (x y : E) (H : s • (x-y)=0) : x=y :=
    sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_left sp.ne')
  rcases eq with h|h|h|h|h|h <;> rw [h] at mw
  · change s • P 0+s • P 1+(-s) • P 2+(-s) • P 3=0 at mw
    left
    apply Q
    calc _ = _ := by module
         _ = 0 := mw
  · change (-s) • P 0+(-s) • P 1+s • P 2+s • P 3=0 at mw
    left
    symm
    apply Q
    calc _ = _ := by module
         _ = 0 := mw
  · change s • P 0+(-s) • P 1+s • P 2+(-s) • P 3=0 at mw
    right; left
    apply Q
    calc _ = _ := by module
         _ = 0 := mw
  · change (-s) • P 0+s • P 1+(-s) • P 2+s • P 3=0 at mw
    right; left
    symm
    apply Q
    calc _ = _ := by module
         _ = 0 := mw
  · change s • P 0+(-s) • P 1+(-s) • P 2+s • P 3=0 at mw
    right; right
    apply Q
    calc _ = _ := by module
         _ = 0 := mw
  · change (-s) • P 0+s • P 1+s • P 2+(-s) • P 3=0 at mw
    right; right
    symm
    apply Q
    calc _ = _ := by module
         _ = 0 := mw



/-- Four equilateral points in an affine plane form a parallelogram.
The labelling is not prescribed. -/
theorem equilateral_four_in_support_plane_parallelogram
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (P : Fin 4 → E) (L : ∀ i j,i≠j → ‖P i-P j‖=1)
    (f : E →ₗ[ℝ] ℝ) (fn : f≠0) (a : ℝ) (plane : ∀ i,f (P i)=a) :
    (P 0+P 1=P 2+P 3) ∨ (P 0+P 2=P 1+P 3) ∨ (P 0+P 3=P 1+P 2) := by
  classical
  have onto : Function.Surjective f := by
    obtain ⟨x,hx⟩ : ∃ x,f x≠0 := by
      by_contra! Z
      exact fn (by ext x; exact Z x)
    intro t
    exact ⟨(t/f x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩
  have rankR : Module.finrank ℝ f.range=1 := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self]
  have rankK : Module.finrank ℝ f.ker=2 := by
    have T := f.finrank_range_add_finrank_ker
    omega
  let V (i : Fin 3) : f.ker := ⟨P i.succ-P 0,by simp [LinearMap.mem_ker,map_sub,plane]⟩
  have dep : ¬ LinearIndependent ℝ V := by
    intro H
    have C := H.fintype_card_le_finrank
    rw [Fintype.card_fin,rankK] at C
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨w0,zero,j,nz⟩ := dep
  let w : Fin 4 → ℝ := Fin.cases (-∑ i,w0 i) w0
  have zw : ∑ i,w i=0 := by rw [Fin.sum_univ_succ];simp [w]
  have qw : ∑ i,w i • P i=0 := by
    have K := congrArg Subtype.val zero
    change (∑ i,w0 i • V i).val=0 at K
    change f.ker.subtype (∑ i,w0 i • V i)=0 at K
    simp only [map_sum,map_smul] at K
    change ∑ i,w0 i • (P i.succ-P 0)=0 at K
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,sub_eq_zero] at K
    rw [Fin.sum_univ_succ]
    simp [w,K,neg_smul]
  exact equilateral_four_affine_dependence_parallelogram P L w zw qw ⟨j.succ,nz⟩



/-- A strict four-point supporting plane gives a parallelogram base in
affine coordinates, with strictly positive heights of the other points. -/
theorem seven_strict_four_face_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (S : Finset (Fin 7)) (C : S.card=4)
    (h : E →ₗ[ℝ] ℝ) (m : ℝ)
    (lo : ∀ i∈S,h (P i)=m) (hi : ∀ i∉S,m<h (P i)) :
    ∃ σ : Fin 7 ≃ Fin 7, ∃ o : E, ∃ B : Module.Basis (Fin 3) ℝ E,
    ∃ x y z : Fin 3 → ℝ, (∀ i,0<z i) ∧
      (P (σ 0)=o ∧ P (σ 1)=o+B 0 ∧ P (σ 2)=o+B 1 ∧ P (σ 3)=o+B 0+B 1) ∧
      (∀ i : Fin 3,P (σ (Fin.natAdd 4 i))=o+x i • B 0+y i • B 1+z i • B 2) := by
  classical
  have NC : (Sᶜ).card=3 := by rw [Finset.card_compl,C,Fintype.card_fin]
  let a₀ : Fin 4 ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans C)).symm
  let b : Fin 3 ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq ((Fintype.card_coe (Sᶜ)).trans NC)).symm
  let a (i : Fin 4) := (a₀ i).val
  let r (i : Fin 3) := (b i).val
  have ai : Function.Injective a := fun i j eq => a₀.injective (Subtype.ext eq)
  have ri : Function.Injective r := fun i j eq => b.injective (Subtype.ext eq)
  have ain (i) : a i∈S := (a₀ i).property
  have rout (i) : r i∉S := Finset.mem_compl.mp (b i).property
  have hn : h≠0 := by
    intro eq
    have H1 := lo (a 0) (ain 0)
    have H2 := hi (r 0) (rout 0)
    rw [eq,LinearMap.zero_apply] at H1 H2
    linarith
  have M := equilateral_four_in_support_plane_parallelogram dim (P ∘ a)
    (fun i j ne=>U _ _ (ai.ne ne)) h hn m (fun i=>lo _ (ain i))
  have sort : ∃ τ : Fin 4 ≃ Fin 4,
      P (a (τ 0))+P (a (τ 3))=P (a (τ 1))+P (a (τ 2)) := by
    rcases M with M|M|M
    · refine ⟨Equiv.swap 1 3,?_⟩
      change P (a 0)+P (a 1)=P (a 3)+P (a 2)
      simpa only [Function.comp_apply,add_comm (P (a 3)) (P (a 2))] using M
    · refine ⟨Equiv.swap 2 3,?_⟩
      exact M
    · exact ⟨Equiv.refl _,M⟩
  obtain ⟨τ,Pa⟩ := sort
  let c := a ∘ τ
  have ci : Function.Injective c := ai.comp τ.injective
  let k : Fin 7 → Fin 7 := Fin.addCases (m := 4) (n := 3) (motive := fun _ => Fin 7) c r
  have kl (i : Fin 4) : k (Fin.castAdd 3 i)=c i := Fin.addCases_left i
  have kr (i : Fin 3) : k (Fin.natAdd 4 i)=r i := Fin.addCases_right i
  have ki : Function.Injective k := by
    intro p q
    induction p using Fin.addCases (m := 4) (n := 3) with
    | left i =>
      induction q using Fin.addCases (m := 4) (n := 3) with
      | left j => intro H; rw [kl,kl] at H; rw [ci H]
      | right j =>
        intro H
        rw [kl,kr] at H
        exact (rout j (H ▸ ain (τ i))).elim
    | right i =>
      induction q using Fin.addCases (m := 4) (n := 3) with
      | left j =>
        intro H
        rw [kl,kr] at H
        exact (rout i (H.symm ▸ ain (τ j))).elim
      | right j => intro H; rw [kr,kr] at H; rw [ri H]
  let σ := Equiv.ofBijective k ⟨ki,Finite.injective_iff_surjective.mp ki⟩
  let o := P (c 0)
  let u := P (c 1)-o
  let v := P (c 2)-o
  let w := P (r 0)-o
  have Hu : h u=0 := by dsimp [u,o,c];rw [map_sub,lo _ (ain _),lo _ (ain _),sub_self]
  have Hv : h v=0 := by dsimp [v,o,c];rw [map_sub,lo _ (ain _),lo _ (ain _),sub_self]
  have Hw : 0<h w := by dsimp [w,o,c];rw [map_sub,lo _ (ain _)]; exact sub_pos.mpr (hi _ (rout 0))
  let V : Fin 3 → E := ![u,v,w]
  have Juv : LinearIndependent ℝ (![v,u] : Fin 2 → E) := by
    rw [linearIndependent_fin2]
    constructor
    · intro X
      change u=0 at X
      have M := U (c 1) (c 0) (ci.ne (by decide))
      change ‖u‖=1 at M
      simp [X] at M
    · intro t H
      have M := equilateral_triple_not_collinear (P (c 0)) (P (c 1)) (P (c 2))
        (U _ _ (ci.ne (by decide))) (U _ _ (ci.ne (by decide))) (U _ _ (ci.ne (by decide))) t
      exact M H.symm
  have J : LinearIndependent ℝ V := by
    rw [Fintype.linearIndependent_iff]
    intro c Z
    rw [Fin.sum_univ_three] at Z
    change c 0 • u+c 1 • v+c 2 • w=0 at Z
    have E := congrArg h Z
    simp [map_add,map_smul,smul_eq_mul,Hu,Hv] at E
    have E2 : c 2=0 := E.resolve_right Hw.ne'
    have E01 : c 0 • u+c 1 • v=0 := by simpa [E2] using Z
    have W := (Fintype.linearIndependent_iff.mp Juv) (![c 1,c 0] : Fin 2 → ℝ)
      (by rw [Fin.sum_univ_two];change c 1 • v+c 0 • u=0; rwa [add_comm])
    intro i
    fin_cases i
    · exact W 1
    · exact W 0
    · exact E2
  let B := basisOfLinearIndependentOfCardEqFinrank J (by simpa [dim])
  have Be (k) : B k=V k := coe_basisOfLinearIndependentOfCardEqFinrank J _ ▸ rfl
  let x (i : Fin 3) := B.repr (P (r i)-o) 0
  let y (i : Fin 3) := B.repr (P (r i)-o) 1
  let z (i : Fin 3) := B.repr (P (r i)-o) 2
  have Z (i) : x i • u+y i • v+z i • w=P (r i)-o := by
    have M := B.sum_repr (P (r i)-o)
    rw [Fin.sum_univ_three,Be,Be,Be] at M
    exact M
  have F0 : σ 0=c 0 := kl (0 : Fin 4)
  have F1 : σ 1=c 1 := kl (1 : Fin 4)
  have F2 : σ 2=c 2 := kl (2 : Fin 4)
  have F3 : σ 3=c 3 := kl (3 : Fin 4)
  refine ⟨σ,o,B,x,y,z,?_,?_,?_⟩
  · intro i
    have Q := congrArg h (Z i)
    simp only [map_add,map_smul,Hu,Hv,smul_zero,zero_add,add_zero,mul_zero,smul_eq_mul] at Q
    change z i*h w=h (P (r i)-o) at Q
    have Q' : z i * h w=h (P (r i))-m :=
      Q.trans (by rw [map_sub,show h o=m from lo _ (ain _)])
    apply (mul_pos_iff_of_pos_right Hw).mp
    rw [Q']
    exact sub_pos.mpr (hi _ (rout i))
  · refine ⟨congrArg P F0,?_,?_,?_⟩
    · rw [F1,Be]; change _=o+u; dsimp [u]; abel
    · rw [F2,Be]; change _=o+v; dsimp [v]; abel
    · rw [F3,Be,Be]; change _=o+u+v
      dsimp [u,v,o,c]
      change P (a (τ 3))=_
      rw [show P (a (τ 3))=P (a (τ 1))+P (a (τ 2))-P (a (τ 0)) from
        eq_sub_of_add_eq (by simpa [add_comm] using Pa)]
      abel
  · intro i
    have j : σ (Fin.natAdd 4 i)=r i := kr i
    rw [j,Be,Be,Be]
    change P (r i)=o+x i • u+y i • v+z i • w
    calc
      _ = o+(P (r i)-o) := by abel
      _ = _ := by rw [←Z i]; abel



/-- This uses only the short direction and vertical direction of a
four-point facet with a split upper layer. -/
theorem prism_height_input
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v w o : E) (h g t : ℝ)
    (edge : ‖(o+v)-o‖=1)
    (Q0 : ‖(o+u+h • w)-(o+u)‖=1)
    (Q1 : ‖(o+u+h • w)-(o+u+v)‖=1)
    (R : ‖(o+u+v+h • w)-(o+u)‖=1)
    (P0 : ‖(o+t • v+g • w)-o‖=1)
    (P1 : ‖(o+t • v+g • w)-(o+v)‖=1) :
    ‖v‖=1 ∧ ‖h • w‖=1 ∧ ‖h • w-v‖=1 ∧ ‖h • w+v‖=1 ∧
      ‖g • w+(t-1) • v‖=1 ∧ ‖g • w+t • v‖=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert edge using 2 <;> abel
  · convert Q0 using 2 <;> abel
  · convert Q1 using 2 <;> abel
  · convert R using 2 <;> abel
  · convert P1 using 2 <;> module
  · convert P0 using 2 <;> abel

theorem norm_affine_comb_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) (s : ℝ) (s0 : 0≤s) (s1 : s≤1) :
    ‖s • p+(1-s) • q‖≤s*‖p‖+(1-s)*‖q‖ := by
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg s0,abs_of_nonneg (sub_nonneg.mpr s1)]
    using norm_add_le (s • p) ((1-s) • q)

theorem cross_height_between
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (h t : ℝ) (M : ‖h • v-u‖≤1) (P : ‖h • v+u‖≤1)
    (lo : -1≤t) (hi : t≤1) : ‖h • v+t • u‖≤1 := by
  let s := (1+t)/2
  have s0 : 0≤s := by dsimp [s]; linarith
  have s1 : s≤1 := by dsimp [s]; linarith
  have H : h • v+t • u=s • (h • v+u)+(1-s) • (h • v-u) := by
    dsimp [s]
    module
  rw [H]
  have B := norm_affine_comb_le (h • v+u) (h • v-u) s s0 s1
  linarith [mul_le_mul_of_nonneg_left P s0,mul_le_mul_of_nonneg_left M (sub_nonneg.mpr s1)]

theorem vertical_zero_offset_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (g t : ℝ) (M : ‖g • v+(t-1) • u‖≤1)
    (P : ‖g • v+t • u‖≤1) (lo : 0≤t) (hi : t≤1) : ‖g • v‖≤1 := by
  have H : g • v=t • (g • v+(t-1) • u)+(1-t) • (g • v+t • u) := by
    module
  rw [H]
  have B := norm_affine_comb_le (g • v+(t-1) • u) (g • v+t • u) t lo hi
  linarith [mul_le_mul_of_nonneg_left M lo,mul_le_mul_of_nonneg_left P (sub_nonneg.mpr hi)]

/-- In the four-point-facet chart, two opposite-layer points are at horizontal
separation one at height h, and the third is between horizontal coordinates
zero and one at height g. These are the norm equations forcing g=h. -/
theorem quadrilateral_layer_heights_equal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (h g t : ℝ) (hp : 0<h) (gp : 0<g) (lo : 0≤t) (hi : t≤1)
    (U : ‖u‖=1) (HV : ‖h • v‖=1)
    (HM : ‖h • v-u‖=1) (HP : ‖h • v+u‖=1)
    (GM : ‖g • v+(t-1) • u‖=1) (GP : ‖g • v+t • u‖=1) : g=h := by
  have G : ‖g • v‖≤1 := vertical_zero_offset_le u v g t GM.le GP.le lo hi
  have gl : g≤h := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos gp] at G
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at HV
    have vpos : 0<‖v‖ := by
      by_contra! N
      have n : ‖v‖=0 := le_antisymm N (norm_nonneg _)
      simp [n] at HV
    exact (mul_le_mul_iff_left₀ vpos).mp (by linarith)
  by_contra ne
  have gh : g<h := lt_of_le_of_ne gl ne
  let s := g/h
  have sp : 0<s := div_pos gp hp
  have s1 : s<1 := (div_lt_one hp).2 gh
  have sh : s*h=g := div_mul_cancel₀ _ hp.ne'
  have gap : ∀ q : ℝ, -1≤q → q≤1 → |q|<1 → ‖g • v+q • u‖<1 := by
    intro q qlo qhi qsmall
    have H : g • v+q • u=s • (h • v+q • u)+(1-s) • (q • u) := by
      rw [smul_add,smul_smul,smul_smul,sh,smul_smul]
      module
    rw [H]
    have B := norm_affine_comb_le (h • v+q • u) (q • u) s sp.le s1.le
    rw [norm_smul,Real.norm_eq_abs,U,mul_one] at B
    have P := mul_le_mul_of_nonneg_left
      (cross_height_between u v h q HM.le HP.le qlo qhi) sp.le
    have Q := mul_lt_mul_of_pos_left qsmall (sub_pos.mpr s1)
    linarith
  by_cases t1 : t<1
  · have absT : |t|<1 := by rwa [abs_of_nonneg lo]
    have D := gap t (by linarith) hi absT
    linarith
  · have E : t=1 := by linarith
    have D := gap (t-1) (by linarith) (by linarith) (by rw [E,sub_self,abs_zero];norm_num)
    linarith


/-- A supported axis star and its transverse seam put the three upper
vertices in a common plane. Coordinates have already been sheared so that
the two seam functionals are the coordinate projections. -/
theorem normalized_prism_star_equal_heights
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (o u v w : E) (t p q r : ℝ) (Pp : 0<p) (Pq : 0<q) (Pr : 0<r)
    (lo : 0≤t) (hi : t≤1) (f h : E →ₗ[ℝ] ℝ)
    (fu : f u=1) (fv : f v=0) (fw : f w=0)
    (hu : h u=0) (hv : h v=0) (hw : h w=1)
    (T : Fin 7 → E) (Eq : T = ![o,o+u,o+v,o+u+v,o+t • v+p • w,o+u+q • w,o+u+v+r • w])
    (U : ∀ i j,i≠j → ‖T i-T j‖=1) : p=q ∧ q=r := by
  let A : Fin 4 → Fin 7 := ![1,3,5,6]
  have Ai : Function.Injective A := by decide
  have AF (i : Fin 4) : f (T (A i))=f o+1 := by
    fin_cases i <;> simp [A,Eq,map_add,map_smul,smul_eq_mul,fu,fv,fw]
  have fn : f≠0 := by
    intro Z
    rw [Z,LinearMap.zero_apply] at fu
    norm_num at fu
  have S := equilateral_four_in_support_plane_parallelogram dim (T ∘ A)
    (fun i j ne => U _ _ (Ai.ne ne)) f fn (f o+1) AF
  have H0 : h (T (A 0))=h o := by simp [A,Eq,hu]
  have H1 : h (T (A 1))=h o := by simp [A,Eq,hu,hv]
  have H2 : h (T (A 2))=h o+q := by simp [A,Eq,hu,hw,smul_eq_mul]
  have H3 : h (T (A 3))=h o+r := by simp [A,Eq,hu,hv,hw,smul_eq_mul]
  have qr : q=r := by
    rcases S with Z|Z|Z
    · have K := congrArg h Z
      simp only [Function.comp_apply,map_add,H0,H1,H2,H3] at K
      linarith
    · have K := congrArg h Z
      simp only [Function.comp_apply,map_add,H0,H1,H2,H3] at K
      linarith
    · have K := congrArg h Z
      simp only [Function.comp_apply,map_add,H0,H1,H2,H3] at K
      linarith
  have E0 : ‖(o+v)-o‖=1 := by simpa [Eq] using U 2 0 (by decide)
  have Q0 : ‖(o+u+q • w)-(o+u)‖=1 := by simpa [Eq] using U 5 1 (by decide)
  have Q1 : ‖(o+u+q • w)-(o+u+v)‖=1 := by simpa [Eq] using U 5 3 (by decide)
  have R : ‖(o+u+v+q • w)-(o+u)‖=1 := by simpa [Eq,←qr] using U 6 1 (by decide)
  have P0 : ‖(o+t • v+p • w)-o‖=1 := by simpa [Eq] using U 4 0 (by decide)
  have P1 : ‖(o+t • v+p • w)-(o+v)‖=1 := by simpa [Eq] using U 4 2 (by decide)
  have ⟨B0,B1,B2,B3,B4,B5⟩ := prism_height_input u v w o q p t E0 Q0 Q1 R P0 P1
  exact ⟨quadrilateral_layer_heights_equal v w q p t Pq Pp lo hi B0 B1 B2 B3 B4 B5, qr⟩



def orientBase (s t : Bool) : Fin 4 → Fin 7 :=
  if s then if t then ![3,2,1,0] else ![1,0,3,2]
  else if t then ![2,3,0,1] else ![0,1,2,3]

theorem orientBase_inj : ∀ s t, Function.Injective (orientBase s t) := by decide
theorem orientBase_low : ∀ s t j, (orientBase s t j).val<4 := by decide

theorem near_cube_and_height_from_axis_star
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (o u v w : E) (x y z : Fin 3 → ℝ) (Z : ∀ k,0<z k)
    (f h : E →ₗ[ℝ] ℝ)
    (fu : f u=1) (fv : f v=0) (fw : f w=0)
    (hu : h u=0) (hv : h v=0) (hw : h w=1)
    (T : Fin 7 → E)
    (B : T 0=o ∧ T 1=o+u ∧ T 2=o+v ∧ T 3=o+u+v)
    (C : ∀ k : Fin 3,T (Fin.natAdd 4 k)=o+x k • u+y k • v+z k • w)
    (U : ∀ i j,i≠j → ‖T i-T j‖=1)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (S : AxisSeam x z i j) (S' : AxisSeam x z i l) (Y : AxisSeam y z j l) :
    ∃ σ : Fin 7 ≃ Fin 7, ∃ o' u' v' w' : E, ∃ t : ℝ,0≤t ∧ t≤1 ∧
      T ∘ σ=![o',o'+u',o'+v',o'+u'+v',o'+t • v'+w',o'+u'+w',o'+u'+v'+w'] ∧ (z i=z j ∧ z j=z l) := by
  classical
  let X (k) := x k+S.k*z k
  let Y' (k) := y k+Y.k*z k
  obtain ⟨BX,BX'⟩ := S.same_star_opposite_layer Z S'
  have XE : (X i=0 ∧ X j=1) ∨ (X i=1 ∧ X j=0) := S.edges
  have YE : (Y' j=0 ∧ Y' l=1) ∨ (Y' j=1 ∧ Y' l=0) := Y.edges
  have XO : X i=0 ∨ X i=1 := XE.elim (fun A=>Or.inl A.1) (fun A=>Or.inr A.1)
  have YO : Y' j=0 ∨ Y' j=1 := YE.elim (fun A=>Or.inl A.1) (fun A=>Or.inr A.1)
  let s : Bool := decide (X i=1)
  let t : Bool := decide (Y' j=1)
  let a : ℝ := if s then 1 else 0
  let b : ℝ := if t then 1 else 0
  let A := 1-2*a
  let D := 1-2*b
  have Xa : X i=a := by cases XO with | inl H => simp [s,a,H] | inr H => simp [s,a,H]
  have Yb : Y' j=b := by cases YO with | inl H => simp [t,b,H] | inr H => simp [t,b,H]
  have Xj : X j=a+A := by dsimp [A]; linarith
  have Xl : X l=a+A := BX.symm.trans Xj
  have Yl : Y' l=b+D := by
    dsimp [D]
    rcases YE with ⟨L,R⟩|⟨L,R⟩ <;> linarith
  let w₀ := w-S.k • u-Y.k • v
  let u₀ := A • u
  let v₀ := D • v
  let o₀ := o+a • u+b • v
  let θ := D*(Y' i-b)
  have azi : a=0 ∨ a=1 := by cases s <;> simp [a]
  have bzi : b=0 ∨ b=1 := by cases t <;> simp [b]
  have θ0 : 0≤θ := by
    have L := Y.low i
    have R := Y.high i
    change 0≤Y' i at L
    change Y' i≤1 at R
    rcases bzi with H|H <;> simp [θ,D,H] <;> linarith
  have θ1 : θ≤1 := by
    have L := Y.low i
    have R := Y.high i
    change 0≤Y' i at L
    change Y' i≤1 at R
    rcases bzi with H|H <;> simp [θ,D,H] <;> linarith
  have θD : θ*D=Y' i-b := by
    have E : D*D=1 := by rcases bzi with H|H <;> norm_num [D,H]
    dsimp [θ]
    calc _ = (D*D)*(Y' i-b) := by ring
         _ = _ := by rw [E,one_mul]
  let j₀ : Fin 3 → Fin 3 := ![i,j,l]
  have J : Function.Injective j₀ := by
    intro a b H
    fin_cases a <;> fin_cases b <;> simp [j₀,ij,il,jl,Ne.symm ij,Ne.symm il,Ne.symm jl] at H ⊢
  let K : Fin 7 → Fin 7 := Fin.addCases (m := 4) (n := 3) (motive:=fun _=>Fin 7)
    (orientBase s t) (Fin.natAdd 4 ∘ j₀)
  have Kl (i : Fin 4) : K (Fin.castAdd 3 i)=orientBase s t i := Fin.addCases_left i
  have Kr (i : Fin 3) : K (Fin.natAdd 4 i)=Fin.natAdd 4 (j₀ i) := Fin.addCases_right i
  have Ki : Function.Injective K := by
    intro p q
    induction p using Fin.addCases (m := 4) (n := 3) with
    | left i =>
      induction q using Fin.addCases (m := 4) (n := 3) with
      | left j => intro E; rw [Kl,Kl] at E; rw [orientBase_inj _ _ E]
      | right j =>
        intro E
        rw [Kl,Kr] at E
        have Q := congrArg (fun u : Fin 7 => u.val) E
        have H := orientBase_low s t i
        simp [Fin.natAdd] at Q
        omega
    | right i =>
      induction q using Fin.addCases (m := 4) (n := 3) with
      | left j =>
        intro E
        rw [Kl,Kr] at E
        have Q := congrArg (fun u : Fin 7 => u.val) E
        have H := orientBase_low s t j
        simp [Fin.natAdd] at Q
        omega
      | right j =>
        intro E
        rw [Kr,Kr] at E
        rw [J ((Fin.natAdd_injective 3 4) E)]
  let σ := Equiv.ofBijective K ⟨Ki,Finite.injective_iff_surjective.mp Ki⟩
  let R := T ∘ σ
  have conv (k : Fin 3) : T (Fin.natAdd 4 k)=o+X k • u+Y' k • v+z k • w₀ := by
    rw [C]
    dsimp [X,Y',w₀]
    module
  have Rp : R 4=o₀+θ • v₀+z i • w₀ := by
    change T (K (Fin.natAdd 4 (0 : Fin 3)))=_
    rw [Kr,show j₀ 0=i from rfl,conv,Xa]
    change _ = o+a • u+b • v+θ • (D • v)+z i • w₀
    rw [smul_smul,θD]
    module
  have Rq : R 5=o₀+u₀+z j • w₀ := by
    change T (K (Fin.natAdd 4 (1 : Fin 3)))=_
    rw [Kr,show j₀ 1=j from rfl,conv,Xj,Yb]
    dsimp [o₀,u₀]
    module
  have Rr : R 6=o₀+u₀+v₀+z l • w₀ := by
    change T (K (Fin.natAdd 4 (2 : Fin 3)))=_
    rw [Kr,show j₀ 2=l from rfl,conv,Xl,Yl]
    dsimp [o₀,u₀,v₀]
    module
  have base : ∀ k : Fin 4, R (Fin.castAdd 3 k)=(![o₀,o₀+u₀,o₀+v₀,o₀+u₀+v₀] : Fin 4 → E) k := by
    intro k
    change T (K (Fin.castAdd 3 k))=_
    rw [Kl]
    fin_cases k <;> cases hs : s <;> cases ht : t <;>
      simp [orientBase,hs,ht,B,o₀,u₀,v₀,A,D,a,b,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] <;> module
  have chart : R=![o₀,o₀+u₀,o₀+v₀,o₀+u₀+v₀,o₀+θ • v₀+z i • w₀,o₀+u₀+z j • w₀,o₀+u₀+v₀+z l • w₀] := by
    funext k
    fin_cases k
    · exact base 0
    · exact base 1
    · exact base 2
    · exact base 3
    · exact Rp
    · exact Rq
    · exact Rr
  let f' := A • (f+S.k • h)
  have A2 : A*A=1 := by rcases azi with H|H <;> norm_num [A,H]
  have F1 : f' u₀=1 := by
    change A*(f+S.k • h) (A • u)=1
    simp [map_smul,smul_eq_mul,fu,hu,A2]
  have F2 : f' v₀=0 := by
    change A*(f+S.k • h) (D • v)=0
    simp [map_smul,smul_eq_mul,fv,hv]
  have F3 : f' w₀=0 := by
    have Fw : (f+S.k • h) w₀=0 := by simp [w₀,map_sub,map_smul,smul_eq_mul,fu,fv,fw,hu,hv,hw]
    change A*(f+S.k • h) w₀=0
    rw [Fw,mul_zero]
  have H1 : h u₀=0 := by simp [u₀,map_smul,hu]
  have H2 : h v₀=0 := by simp [v₀,map_smul,hv]
  have H3 : h w₀=1 := by simp [w₀,map_sub,map_smul,hw,hu,hv]
  have eq := normalized_prism_star_equal_heights dim o₀ u₀ v₀ w₀ θ (z i) (z j) (z l)
    (Z i) (Z j) (Z l) θ0 θ1 f' h F1 F2 F3 H1 H2 H3 R chart
    (fun i j ne => U _ _ (σ.injective.ne ne))
  exact ⟨σ,o₀,u₀,v₀,z j • w₀,θ,θ0,θ1,(by simpa only [eq.1,←eq.2] using chart),eq⟩



def StrictFacet {E : Type*} [AddCommGroup E] [Module ℝ E]
 (P : Fin 7 → E) (T : Finset (Fin 7)) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ, ∃ m : ℝ, (∀ i ∈ T, f (P i)=m) ∧ (∀ i ∉ T, m < f (P i))


theorem seven_four_face_near_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1) (A : Finset (Fin 7)) (Ac : A.card=4)
    (S : StrictFacet P A) :
    ∃ σ : Fin 7 ≃ Fin 7, ∃ o u v w : E, ∃ t : ℝ,0≤t ∧ t≤1 ∧
      P ∘ σ=![o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w] := by
  obtain ⟨h,m,lo,hi⟩ := S
  obtain ⟨σ,o,B,x,y,z,Z,TB,TU⟩ := seven_strict_four_face_chart dim P U A Ac h m lo hi
  let T := P ∘ σ
  let fx := B.coord 0
  let fy := B.coord 1
  let fz := B.coord 2
  have fi (i j : Fin 3) : B.coord i (B j) = if j=i then 1 else 0 := by
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  have xu : fx (B 0)=1 := by simp [fx,fi]
  have xv : fx (B 1)=0 := by simpa [fx] using fi 0 1
  have xw : fx (B 2)=0 := by simpa [fx] using fi 0 2
  have yu : fy (B 0)=0 := by simpa [fy] using fi 1 0
  have yv : fy (B 1)=1 := by simp [fy,fi]
  have yw : fy (B 2)=0 := by simpa [fy] using fi 1 2
  have zu : fz (B 0)=0 := by simpa [fz] using fi 2 0
  have zv : fz (B 1)=0 := by simpa [fz] using fi 2 1
  have zw : fz (B 2)=1 := by simp [fz,fi]
  have TUU (i j : Fin 7) (ne : i≠j) : ‖T i-T j‖=1 := U _ _ (σ.injective.ne ne)
  have Q := seven_quad_chart_has_axis_seams dim o (B 0) (B 1) (B 2) x y z Z fz zu zv zw T TB TU TUU
  obtain ⟨i,j,l,ij,il,jl,Q⟩ := mixed_axis_star x y z Z Q
  rcases Q with ⟨⟨S₁⟩,⟨S₂⟩,⟨Y⟩⟩|⟨⟨S₁⟩,⟨S₂⟩,⟨Y⟩⟩
  · obtain ⟨ρ,o',u',v',w',t,tl,th,E,_⟩ := near_cube_and_height_from_axis_star dim o (B 0) (B 1) (B 2)
      x y z Z fx fz xu xv xw zu zv zw T TB TU TUU i j l ij il jl S₁ S₂ Y
    exact ⟨ρ.trans σ,o',u',v',w',t,tl,th,E⟩
  · let η : Fin 7 ≃ Fin 7 := Equiv.swap 1 2
    let T' := T ∘ η
    have B' : T' 0=o ∧ T' 1=o+B 1 ∧ T' 2=o+B 0 ∧ T' 3=o+B 1+B 0 := by
      refine ⟨TB.1,TB.2.2.1,TB.2.1,?_⟩
      change P (σ 3)=o+B 1+B 0
      rw [TB.2.2.2]
      abel
    have TUp (k : Fin 3) : T' (Fin.natAdd 4 k)=o+y k • B 1+x k • B 0+z k • B 2 := by
      change T (Equiv.swap (1 : Fin 7) 2 (Fin.natAdd 4 k))=_
      have NE₁ : Fin.natAdd 4 k≠(1 : Fin 7) := by
        intro R
        have M := congrArg (fun a : Fin 7 => a.val) R
        simp [Fin.natAdd] at M <;> omega
      have NE₂ : Fin.natAdd 4 k≠(2 : Fin 7) := by
        intro R
        have M := congrArg (fun a : Fin 7 => a.val) R
        simp [Fin.natAdd] at M <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne NE₁ NE₂]
      change P (σ (Fin.natAdd 4 k))=_
      rw [TU]
      abel
    obtain ⟨ρ,o',u',v',w',t,tl,th,E,_⟩ := near_cube_and_height_from_axis_star dim o (B 1) (B 0) (B 2)
      y x z Z fy fz yv yu yw zv zu zw T' B' TUp
      (fun i j ne=>TUU _ _ (η.injective.ne ne)) i j l ij il jl S₁ S₂ Y
    exact ⟨ρ.trans (η.trans σ),o',u',v',w',t,tl,th,E⟩

end SWPrismGeometry
end TruthMines.FewDistances.LargeRatio
