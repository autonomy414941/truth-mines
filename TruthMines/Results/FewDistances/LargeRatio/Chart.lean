module

public import TruthMines.Results.FewDistances.LargeRatio.NearCubeNorm
public import TruthMines.Results.FewDistances.LargeRatio.SixGeometry

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWChart
open SWNearCubeNorm SWSixGeometry
/-- Relabel the missing edge to the z-axis, as in the two seven-point
counting lemmas. This is an exact affine chart, not a limit statement. -/
theorem rotate_near_cube_shape
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (o u v w : E) (t : ℝ) :
    ({o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w} : Set E) =
    (fun x : Point3 => o+w+x.1 • (-w)+x.2.1 • u+x.2.2 • v) '' sevenCorners t := by
  ext p
  constructor
  · intro H
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H
    rcases H with H|H|H|H|H|H|H
    · refine ⟨(1,0,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,1,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,0,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,1,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,0,t),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,1,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,1,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
  · rintro ⟨q,Q,rfl⟩
    simp only [sevenCorners,Set.mem_setOf_eq] at Q
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases Q with Q|Q|Q|Q|Q|Q|Q <;> rw [Q] <;> dsimp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by module)))))
    · exact Or.inl (by module)
    · exact Or.inr (Or.inr (Or.inl (by module)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by module))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by module))))))
    · exact Or.inr (Or.inl (by module))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by module))))


/-- The set normal form supplies an invertible affine chart and retains
the ordinary unit distances between its seven labelled coordinates. -/
theorem near_cube_form_has_affine_linear_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (o u v w : E) (t : ℝ)
    (Q : Set.range P=({o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w} : Set E)) :
    ∃ T : Point3 →ₗ[ℝ] E, Function.Bijective T ∧
      Set.range P=(fun p=>o+w+T p) '' sevenCorners t ∧
      (∀ p∈sevenCorners t,∀ q∈sevenCorners t,p≠q → ‖T (p-q)‖=1) := by
  let V : Fin 3 → E := ![-w,u,v]
  let F := Submodule.span ℝ (Set.range V)
  have mu : u∈F := Submodule.subset_span ⟨1,rfl⟩
  have mv : v∈F := Submodule.subset_span ⟨2,rfl⟩
  have mw : w∈F := by
    have H : -w∈F := Submodule.subset_span ⟨0,rfl⟩
    simpa only [neg_neg] using F.neg_mem H
  have Lsp : shortOffsetSpan P o≤F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,mem,rfl⟩
    change p-o∈F
    rw [Q] at mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [sub_self]; exact F.zero_mem
    · simpa using mu
    · simpa using mv
    · convert F.add_mem mu mv using 1 <;> abel
    · convert F.add_mem (F.smul_mem t mv) mw using 1 <;> abel
    · convert F.add_mem mu mw using 1 <;> abel
    · convert F.add_mem (F.add_mem mu mv) mw using 1 <;> abel
  have span := five_class_points_span_ambient dim P o U (by decide)
  have I : LinearIndependent ℝ V :=
    linearIndependent_of_top_le_span_of_card_le_finrank (span ▸ Lsp) (by simp [dim])
  let B := basisOfLinearIndependentOfCardEqFinrank I (by simp [dim])
  have Be (k) : B k=V k := coe_basisOfLinearIndependentOfCardEqFinrank I _ ▸ rfl
  let T : Point3 →ₗ[ℝ] E :=
    { toFun := fun p=>p.1 • (-w)+p.2.1 • u+p.2.2 • v
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; module
      map_smul' := by
        intro c x
        change (c*x.1) • (-w)+(c*x.2.1) • u+(c*x.2.2) • v =
          c • (x.1 • (-w)+x.2.1 • u+x.2.2 • v)
        rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul] }
  have TI : Function.Injective T := by
    intro a b M
    have coordinates (i j : Fin 3) : (B.coord i) (V j)=(if j=i then 1 else 0) := by
      rw [←Be,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    have Q0 := congrArg (B.coord 0) M
    have Q1 := congrArg (B.coord 1) M
    have Q2 := congrArg (B.coord 2) M
    change (B.coord 0) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 0) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q0
    change (B.coord 1) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 1) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q1
    change (B.coord 2) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 2) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q2
    norm_num [map_add,map_smul,coordinates,smul_eq_mul] at Q0 Q1 Q2
    exact Prod.ext Q0 (Prod.ext Q1 Q2)
  have TS : Function.Surjective T := by
    intro p
    refine ⟨(B.repr p 0,B.repr p 1,B.repr p 2),?_⟩
    have H := B.sum_repr p
    rw [Fin.sum_univ_three,Be,Be,Be] at H
    exact H
  have QQ : Set.range P=(fun p=>o+w+T p) '' sevenCorners t := by
    rw [Q,rotate_near_cube_shape]
    congr 1
    funext p
    dsimp [T]
    abel
  refine ⟨T,⟨TI,TS⟩,QQ,?_⟩
  intro p pp q qp neq
  obtain ⟨i,Ip⟩ : o+w+T p∈Set.range P := by rw [QQ]; exact ⟨p,pp,rfl⟩
  obtain ⟨j,Iq⟩ : o+w+T q∈Set.range P := by rw [QQ]; exact ⟨q,qp,rfl⟩
  have ij : i≠j := by
    intro Eq
    apply neq
    apply TI
    exact add_left_cancel (Ip.symm.trans ((congrArg P Eq).trans Iq))
  have H := U i j ij
  rw [Ip,Iq] at H
  convert H using 2
  rw [map_sub]
  abel

end SWChart
end TruthMines.FewDistances.LargeRatio
