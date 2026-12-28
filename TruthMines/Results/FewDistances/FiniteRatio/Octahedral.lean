module

public import TruthMines.Results.FewDistances.FiniteRatio.SlabGeometry

@[expose] public section

namespace TruthMines.FewDistances.FiniteRatio

variable {α : Type*}

namespace SWSixFiniteOcta
open scoped BigOperators

def comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Fin 3 → E) (x : Fin 3 → ℝ) : E := ∑ i, x i • u i

noncomputable def axisSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem axisSign_abs (x : ℝ) : |axisSign x| = 1 := by
  unfold axisSign
  split <;> norm_num

theorem axisSign_smul_abs (x : ℝ) : axisSign x * |x| = x := by
  unfold axisSign
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_mul,one_mul,abs_of_nonpos (le_of_not_ge (by assumption)),neg_neg]

theorem norm_comb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3 → E) (unit : ∀ k, ‖u k‖=1) (x : Fin 3 → ℝ) :
    ‖comb u x‖ ≤ ∑ k, |x k| := by
  calc
    ‖comb u x‖ ≤ ∑ k, ‖x k • u k‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul,Real.norm_eq_abs,unit]

theorem abs_coord_le_norm_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3 → E) (unit : ∀ k, ‖u k‖=1)
    (edges : ∀ i j,i≠j → ∀ s t : ℝ, |s|=1 → |t|=1 →
      ‖(1/2:ℝ) • (s • u i+t • u j)‖=1)
    (x : Fin 3 → ℝ) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ordered : |x k| ≤ |x j|) : |x i| ≤ ‖comb u x‖ := by
  let s := axisSign (x i)
  let t := axisSign (x j)
  let d := (1/2:ℝ) • (s • u i+t • u j)
  have su : |s|=1 := axisSign_abs _
  have tu : |t|=1 := axisSign_abs _
  have de : ‖d‖=1 := edges i j ij s t su tu
  obtain ⟨f, fn, fe⟩ := exists_dual_vector'' ℝ d
  rw [de] at fe
  change f d=1 at fe
  have fbound (a : Fin 3) : |f (u a)|≤1 := by
    simpa [Real.norm_eq_abs,unit] using (f.le_opNorm (u a)).trans (by simpa [unit] using fn)
  have sF : s * f (u i) ≤ 1 := by
    calc
      _ ≤ |s * f (u i)| := le_abs_self _
      _ ≤ _ := by simpa [abs_mul,su] using fbound i
  have tF : t * f (u j) ≤ 1 := by
    calc
      _ ≤ |t * f (u j)| := le_abs_self _
      _ ≤ _ := by simpa [abs_mul,tu] using fbound j
  have sum : (1/2:ℝ) * (s * f (u i) + t * f (u j)) = 1 := by
    simpa [d,map_smul,smul_eq_mul,mul_add] using fe
  have fs : s * f (u i)=1 := by linarith
  have ft : t * f (u j)=1 := by linarith
  have fi : x i * f (u i)=|x i| := by
    calc
      _ = (s * |x i|) * f (u i) := by rw [show s * |x i| = x i from axisSign_smul_abs _]
      _ = |x i| * (s * f (u i)) := by ring
      _ = _ := by rw [fs,mul_one]
  have fj : x j * f (u j)=|x j| := by
    calc
      _ = (t * |x j|) * f (u j) := by rw [show t * |x j|=x j from axisSign_smul_abs _]
      _ = |x j| * (t * f (u j)) := by ring
      _ = _ := by rw [ft,mul_one]
  have fk : -|x k| ≤ x k * f (u k) := by
    have H : |x k * f (u k)|≤|x k| := by
      rw [abs_mul]
      calc
        _ ≤ |x k| * 1 := mul_le_mul_of_nonneg_left (fbound k) (abs_nonneg _)
        _ = _ := mul_one _
    exact (neg_le_neg H).trans (neg_abs_le _)
  have sc : f (comb u x)=x i * f (u i)+x j * f (u j)+x k * f (u k) := by
    unfold comb
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> (first | contradiction | simp only [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;> ring)
  have clos := (f.le_opNorm (comb u x)).trans
    (calc
      _ ≤ 1 * ‖comb u x‖ := mul_le_mul_of_nonneg_right fn (norm_nonneg _)
      _ = _ := one_mul _)
  have h : f (comb u x) ≤ ‖comb u x‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using clos)
  rw [sc,fi,fj] at h
  linarith

end SWSixFiniteOcta

namespace SWSixFiniteOcta

theorem signed_offset_abs (v : ℝ) (h : |v|≤1/2) :
    |v-axisSign v/2| = 1/2-|v| := by
  unfold axisSign
  by_cases z : 0≤v
  · simp only [z,ite_true,abs_of_nonneg z] at *
    rw [abs_of_nonpos (by linarith)]
    ring
  · have vz : v≤0 := le_of_not_ge z
    simp only [z,ite_false,abs_of_nonpos vz] at *
    rw [abs_of_nonneg (by linarith)]
    ring

theorem corner_diagonal_only (x : Fin 3→ℝ)
    (box : ∀ i, |x i|≤1/2) (x0 : 0<x 0)
    (edge1 : 1 ≤ |x 0|+|x 1-axisSign (x 1)/2|+|x 2|)
    (edge2 : 1 ≤ |x 0|+|x 1|+|x 2-axisSign (x 2)/2|) :
    x 0=1/2 ∧ |x 1|=|x 2| := by
  rw [abs_of_pos x0,signed_offset_abs _ (box 1)] at edge1
  rw [abs_of_pos x0,signed_offset_abs _ (box 2)] at edge2
  have h := box 0
  rw [abs_of_pos x0] at h
  exact ⟨by linarith,by linarith⟩

theorem comb_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Fin 3→E) (x y : Fin 3→ℝ) :
    comb u (fun i=>x i-y i) = comb u x-comb u y := by
  simp [comb,sub_smul,Finset.sum_sub_distrib]

theorem comb_unit_axis {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Fin 3→E) (i : Fin 3) (t : ℝ) :
    comb u (fun j=>if i=j then t else 0)=t • u i := by
  simp [comb,ite_smul,Finset.mem_univ]

theorem diagonal_offset_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3→E)
    (edges : ∀ i j,i≠j → ∀ s t : ℝ, |s|=1 → |t|=1 →
      ‖(1/2:ℝ) • (s • u i+t • u j)‖=1)
    (x : Fin 3→ℝ) (x0 : x 0=1/2) (h : |x 1|=|x 2|) :
    ‖comb u x-(1/2:ℝ) • u 0‖=2*|x 1| := by
  have eq : comb u x-(1/2:ℝ) • u 0=
            (2*|x 1|) • ((1/2:ℝ) • ((axisSign (x 1)) • u 1+(axisSign (x 2)) • u 2)) := by
    rw [comb,Fin.sum_univ_three,x0]
    simp_rw [smul_add,smul_smul]
    have t1 : 2*|x 1| *((1/2:ℝ)*axisSign (x 1))=x 1 := by
      calc
        _ = axisSign (x 1)*|x 1| := by ring
        _ = _ := axisSign_smul_abs _
    have t2 : 2*|x 1| *((1/2:ℝ)*axisSign (x 2))=x 2 := by
      calc
        _ = axisSign (x 2)*|x 2| := by rw [h]; ring
        _ = _ := axisSign_smul_abs _
    rw [t1,t2]
    abel
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    edges 1 2 (by decide) _ _ (axisSign_abs _) (axisSign_abs _),mul_one]

end SWSixFiniteOcta

namespace SWSixFiniteOcta

theorem abs_coord_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3→E) (unit : ∀ k,‖u k‖=1)
    (edges : ∀ i j,i≠j → ∀ s t : ℝ, |s|=1 → |t|=1 →
      ‖(1/2:ℝ) • (s • u i+t • u j)‖=1)
    (x : Fin 3→ℝ) (i : Fin 3) : |x i|≤‖comb u x‖ := by
  fin_cases i
  · rcases le_total |x 2| |x 1| with h|h
    · exact abs_coord_le_norm_comb u unit edges x 0 1 2 (by decide) (by decide) (by decide) h
    · exact abs_coord_le_norm_comb u unit edges x 0 2 1 (by decide) (by decide) (by decide) h
  · rcases le_total |x 2| |x 0| with h|h
    · exact abs_coord_le_norm_comb u unit edges x 1 0 2 (by decide) (by decide) (by decide) h
    · exact abs_coord_le_norm_comb u unit edges x 1 2 0 (by decide) (by decide) (by decide) h
  · rcases le_total |x 1| |x 0| with h|h
    · exact abs_coord_le_norm_comb u unit edges x 2 0 1 (by decide) (by decide) (by decide) h
    · exact abs_coord_le_norm_comb u unit edges x 2 1 0 (by decide) (by decide) (by decide) h

theorem opposite_signed_offset_abs (x : ℝ) : |x+axisSign x/2|=|x|+1/2 := by
  unfold axisSign
  by_cases h : 0≤x
  · rw [if_pos h,abs_of_nonneg h,abs_of_nonneg (by linarith)]
  · rw [if_neg h,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring

theorem coords_at_octa_corners
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3→E) (unit : ∀ k,‖u k‖=1)
    (edges : ∀ i j,i≠j → ∀ s t : ℝ, |s|=1 → |t|=1 →
      ‖(1/2:ℝ) • (s • u i+t • u j)‖=1)
    (x : Fin 3→ℝ) (r : ℝ) (small : r<1/2)
    (near : ‖comb u x-(1/2:ℝ) • u 0‖≤r)
    (global : ∀ (i : Fin 3) (s : ℝ), |s|=1 → ‖comb u x-(s/2) • u i‖≤1)
    (cross : ∀ (i : Fin 3), i≠0 → ∀ s : ℝ, |s|=1 → ‖comb u x-(s/2) • u i‖=1) :
    x 0=1/2 ∧ |x 1|=|x 2| := by
  have unitminus (i : Fin 3) (s : ℝ) :
      comb u (fun j=>x j-(if i=j then s/2 else 0)) =
      comb u x-(s/2) • u i := by rw [comb_sub,comb_unit_axis]
  have bounds (i : Fin 3) : |x i|≤1/2 := by
    let s := -axisSign (x i)
    have ps : |s|=1 := by simp [s,axisSign_abs]
    have v := abs_coord_le_norm u unit edges (fun j=>x j-(if i=j then s/2 else 0)) i
    rw [unitminus] at v
    have w := v.trans (global i s ps)
    simp only [ite_true] at w
    have al : |x i-s/2|=|x i|+1/2 := by
      have H : -(s/2)=axisSign (x i)/2 := by dsimp [s]; ring
      rw [sub_eq_add_neg,H]
      exact opposite_signed_offset_abs (x i)
    rw [al] at w
    linarith
  have p0 : 0<x 0 := by
    have v := abs_coord_le_norm u unit edges
      (fun j=>x j-(if (0:Fin 3)=j then (1:ℝ)/2 else 0)) 0
    rw [unitminus] at v
    have w := v.trans near
    simp only [ite_true] at w
    linarith [(abs_le.mp w).1]
  have edgeX (i : Fin 3) (ne : i≠0) :
      ∑ k, |x k-(if i=k then axisSign (x i)/2 else 0)| ≥ 1 := by
    have h := norm_comb_le u unit (fun k=>x k-(if i=k then axisSign (x i)/2 else 0))
    rw [unitminus,cross i ne _ (axisSign_abs _)] at h
    exact h
  apply corner_diagonal_only x bounds p0
  · have e := edgeX 1 (by decide)
    simpa [Fin.sum_univ_three] using e
  · have e := edgeX 2 (by decide)
    simpa [Fin.sum_univ_three] using e

end SWSixFiniteOcta

namespace SWSixFiniteOcta
open scoped BigOperators

noncomputable def octCenter : Fin 3→ℝ := ![(1/2:ℝ),0,0]

theorem five_impossible_in_octahedral_class
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin 3→E) (unit : ∀ k,‖u k‖=1)
    (edges : ∀ i j,i≠j → ∀ s t : ℝ, |s|=1 → |t|=1 →
      ‖(1/2:ℝ) • (s • u i+t • u j)‖=1)
    (P : Finset (Fin 3→ℝ)) (hc : octCenter∈P) (large : 5≤P.card)
    (r : ℝ) (pos : 0<r) (small : r<1/2)
    (short : ∀ x∈P,∀ y∈P,x≠y→‖comb u x-comb u y‖=r)
    (glob : ∀ x∈P,∀ (i : Fin 3) (s : ℝ), |s|=1 → ‖comb u x-(s/2) • u i‖≤1)
    (cross : ∀ x∈P,∀ i : Fin 3, i≠0 → ∀ s : ℝ, |s|=1 →
      ‖comb u x-(s/2) • u i‖=1) : False := by
  classical
  have c0 : comb u octCenter=(1/2:ℝ) • u 0 := by
    simp [octCenter,comb,Fin.sum_univ_three]
  let pp : Fin 3→ℝ := ![(1/2:ℝ),r/2,r/2]
  let pn : Fin 3→ℝ := ![(1/2:ℝ),r/2,-(r/2)]
  let np : Fin 3→ℝ := ![(1/2:ℝ),-(r/2),r/2]
  let nn : Fin 3→ℝ := ![(1/2:ℝ),-(r/2),-(r/2)]
  let T : Finset (Fin 3→ℝ) := {octCenter,pp,pn,np,nn}
  have bound : T.card≤5 := Finset.card_le_five
  have included : P ⊆ T := by
    intro x hx
    by_cases ec : x=octCenter
    · simp [T,ec]
    have sep := short x hx octCenter hc ec
    rw [c0] at sep
    obtain ⟨x0,xx⟩ := coords_at_octa_corners u unit edges x r small
      (le_of_eq sep) (glob x hx) (cross x hx)
    have len := diagonal_offset_length u edges x x0 xx
    rw [sep] at len
    have a : |x 1|=r/2 := by linarith
    have b : |x 2|=r/2 := xx.symm.trans a
    have rn : 0≤r/2 := by positivity
    rcases (abs_eq rn).mp a with h1|h1 <;> rcases (abs_eq rn).mp b with h2|h2
    · have q : x=pp := by funext i; fin_cases i <;> norm_num [pp,x0,h1,h2]
      simp [T,q]
    · have q : x=pn := by funext i; fin_cases i <;> norm_num [pn,x0,h1,h2]
      simp [T,q]
    · have q : x=np := by funext i; fin_cases i <;> norm_num [np,x0,h1,h2]
      simp [T,q]
    · have q : x=nn := by funext i; fin_cases i <;> norm_num [nn,x0,h1,h2]
      simp [T,q]
  have eq : P=T := Finset.eq_of_subset_of_card_le included (bound.trans large)
  have pM : pp∈P := by simp [eq,T]
  have nM : nn∈P := by simp [eq,T]
  have ne : pp≠nn := by
    intro h
    have v := congrFun h 1
    norm_num [pp,nn] at v
    linarith
  have n := short pp pM nn nM ne
  have en : comb u pp-comb u nn=(2*r) • ((1/2:ℝ) • ((1:ℝ) • u 1+(1:ℝ) • u 2)) := by
    rw [←comb_sub]
    simp [comb,Fin.sum_univ_three,pp,nn,smul_add,smul_smul]
    module
  rw [en,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    edges 1 2 (by decide) 1 1 (by norm_num) (by norm_num),mul_one] at n
  linarith

end SWSixFiniteOcta

namespace SWSixFiniteFM
open scoped BigOperators SWSixFiniteOcta

theorem paired_covers (A B : Fin 3→Fin 6) (Ai : Function.Injective A)
    (Bi : Function.Injective B) (AB : ∀ i j,A i≠B j) :
    ∀ z : Fin 6, (∃ i,A i=z) ∨ (∃ i,B i=z) := by
  let m : Sum (Fin 3) (Fin 3) → Fin 6 := Sum.elim A B
  have mI : Function.Injective m := by
    intro x y e
    cases x <;> cases y
    · congr 1
      exact Ai e
    · exact (AB _ _ e).elim
    · exact (AB _ _ e.symm).elim
    · congr 1
      exact Bi e
  have mB := (Fintype.bijective_iff_injective_and_card m).mpr ⟨mI,by decide⟩
  intro z
  obtain ⟨u,e⟩ := mB.2 z
  cases u
  · exact Or.inl ⟨_,e⟩
  · exact Or.inr ⟨_,e⟩

theorem reindex_reflection
    {E : Type*} [AddCommGroup E] (Z : Fin 6→E) (h : Reflective Z) (z : Fin 6) :
    ∃ A B : Fin 3→Fin 6, Function.Injective A ∧ Function.Injective B ∧
      (∀ i j,A i≠B j) ∧ A 0=z ∧ ∃ c,∀ i,Z (A i)+Z (B i)=c := by
  classical
  obtain ⟨A,B,Ai,Bi,AB,c,h⟩ := h
  rcases paired_covers A B Ai Bi AB z with ⟨j,e⟩|⟨j,e⟩
  · let ρ := Equiv.swap (0:Fin 3) j
    exact ⟨A∘ρ,B∘ρ,Ai.comp ρ.injective,Bi.comp ρ.injective,
      fun i j=>AB (ρ i) (ρ j),by simpa [ρ],c,fun i=>h (ρ i)⟩
  · let ρ := Equiv.swap (0:Fin 3) j
    exact ⟨B∘ρ,A∘ρ,Bi.comp ρ.injective,Ai.comp ρ.injective,
      fun i j=>(AB (ρ j) (ρ i)).symm,by simpa [ρ],c,fun i=>by simpa [add_comm] using h (ρ i)⟩

theorem reflected_large_class_impossible
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (Z : Fin 6→E) (unitZ : ∀ i j,i≠j→‖Z i-Z j‖=1)
    (reflected : Reflective Z) (P : Finset E) (center_mem : Z 4∈P) (big : 5≤P.card)
    (r : ℝ) (pos : 0<r) (small : r<1/2)
    (short : ∀ x∈P,∀ y∈P,x≠y→‖x-y‖=r)
    (global : ∀ x∈P,∀ j,‖x-Z j‖≤1)
    (cross : ∀ x∈P,∀ j,j≠4→‖x-Z j‖=1) : False := by
  classical
  obtain ⟨A,B,Ai,Bi,AB,a0,c,paired⟩ := reindex_reflection Z reflected 4
  let w (i : Fin 3) := Z (A i)-Z (B i)
  let M : E := (1/2:ℝ) • c
  have Az (i : Fin 3) : Z (A i)-M=(1/2:ℝ) • w i := by
    dsimp [M,w]
    linear_combination (norm := module) (1/2:ℝ) • (paired i)
  have Bz (i : Fin 3) : Z (B i)-M=((-1/2):ℝ) • w i := by
    dsimp [M,w]
    linear_combination (norm := module) (1/2:ℝ) • (paired i)
  let W := Submodule.span ℝ (Set.range w)
  have src (i : Fin 6) : Z i-M∈W := by
    rcases paired_covers A B Ai Bi AB i with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [Az]
      exact W.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    · rw [Bz]
      exact W.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
  have wr : Module.finrank ℝ W=3 := by
    have up := Submodule.finrank_mono (le_top : W≤⊤)
    rw [finrank_top,dim] at up
    by_contra! C
    let X (i : Fin 6) : W := ⟨Z i-M,src i⟩
    have eu (i j : Fin 6) (ne : i≠j) : ‖X i-X j‖=1 := by
      change ‖(Z i-M)-(Z j-M)‖=1
      rw [show (Z i-M)-(Z j-M)=Z i-Z j by abel,unitZ i j ne]
    have h := TruthMines.FewDistances.LargeRatio.SWSixGeometry.planar_equilateral_card_le_four
      (show Module.finrank ℝ W≤2 by omega) X 1 (by norm_num) eu
    simp at h
  have indep : LinearIndependent ℝ w := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 3) = Module.finrank ℝ W
    simp [wr]
  let b := basisOfLinearIndependentOfCardEqFinrank indep (by simp [dim])
  have wB : (↑b : Fin 3→E)=w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let coord (x : E) : Fin 3→ℝ := b.equivFun (x-M)
  have coordI : Function.Injective coord := by
    intro x y e
    have := b.equivFun.injective e
    exact sub_left_inj.mp this
  have coordSum (x : E) : SWSixFiniteOcta.comb w (coord x)=x-M := by
    simpa [SWSixFiniteOcta.comb,coord,wB] using b.sum_equivFun (x-M)
  have combI : Function.Injective (SWSixFiniteOcta.comb w) := by
    intro x y eq
    have rep (a : Fin 3→ℝ) : SWSixFiniteOcta.comb w a=b.equivFun.symm a := by
      have h := b.sum_equivFun (b.equivFun.symm a)
      simpa [SWSixFiniteOcta.comb,wB] using h
    exact b.equivFun.symm.injective (by rwa [rep,rep] at eq)
  let Q := P.image coord
  have QC : SWSixFiniteOcta.octCenter ∈ Q := by
    have e : coord (Z 4)=SWSixFiniteOcta.octCenter := by
      apply combI
      rw [coordSum,←a0,Az]
      simp [SWSixFiniteOcta.octCenter,SWSixFiniteOcta.comb,Fin.sum_univ_three]
    exact Finset.mem_image.mpr ⟨Z 4,center_mem,e⟩
  have qb : 5≤Q.card := by
    rwa [Finset.card_image_of_injective _ coordI]
  have wu (i : Fin 3) : ‖w i‖=1 := unitZ _ _ (AB i i)
  have ed (i j : Fin 3) (ne : i≠j) (s t : ℝ) (hs : |s|=1) (ht : |t|=1) :
      ‖(1/2:ℝ) • (s • w i+t • w j)‖=1 := by
    have h11 : (1/2:ℝ) • ((1:ℝ) • w i+(1:ℝ) • w j)=Z (A i)-Z (B j) := by
      dsimp [w]; linear_combination (norm := module) (-1/2:ℝ) • (paired i)-( -1/2:ℝ) • (paired j)
    have h10 : (1/2:ℝ) • ((1:ℝ) • w i+(-1:ℝ) • w j)=Z (A i)-Z (A j) := by
      dsimp [w]; linear_combination (norm := module) (-1/2:ℝ) • (paired i)-( -1/2:ℝ) • (paired j)
    have h01 : (1/2:ℝ) • ((-1:ℝ) • w i+(1:ℝ) • w j)=Z (B i)-Z (B j) := by
      dsimp [w]; linear_combination (norm := module) (-1/2:ℝ) • (paired i)-( -1/2:ℝ) • (paired j)
    have h00 : (1/2:ℝ) • ((-1:ℝ) • w i+(-1:ℝ) • w j)=Z (B i)-Z (A j) := by
      dsimp [w]; linear_combination (norm := module) (-1/2:ℝ) • (paired i)-( -1/2:ℝ) • (paired j)
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hs with rfl|rfl <;>
      rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ht with rfl|rfl
    · rw [h11,unitZ _ _ (AB i j)]
    · rw [h10,unitZ _ _ (Ai.ne ne)]
    · rw [h01,unitZ _ _ (Bi.ne ne)]
    · rw [h00,unitZ _ _ (AB j i).symm]
  apply SWSixFiniteOcta.five_impossible_in_octahedral_class w wu ed Q QC qb r pos small
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [coordSum,coordSum,show (a-M)-(b-M)=a-b by abel]
    exact short a ha b hb (fun e=>ne (congrArg coord e))
  · intro z hz i s hs
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    rw [coordSum]
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hs with rfl|rfl
    · rw [← Az,show (q-M)-(Z (A i)-M)=q-Z (A i) by abel]
      exact global q hq _
    · rw [← Bz,show (q-M)-(Z (B i)-M)=q-Z (B i) by abel]
      exact global q hq _
  · intro z hz i ne s hs
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    rw [coordSum]
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hs with rfl|rfl
    · rw [← Az,show (q-M)-(Z (A i)-M)=q-Z (A i) by abel]
      exact cross q hq _ (fun e=>ne (Ai (e.trans a0.symm)))
    · rw [← Bz,show (q-M)-(Z (B i)-M)=q-Z (B i) by abel]
      exact cross q hq _ (fun e=>AB 0 i (a0.trans e.symm))

end SWSixFiniteFM

namespace SWSixFiniteFM

theorem two_large_four_unit_anchors_impossible
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (B : AffineBasis (Fin 4) ℝ E)
    (BU : ∀ i j,i≠j→‖B i-B j‖=1)
    (C : Bool→Finset E) (large : ∀ s,5≤(C s).card)
    (r : ℝ) (pos : 0<r) (small : r<1/2)
    (short : ∀ s,∀ x∈C s,∀ y∈C s,x≠y→‖x-y‖=r)
    (anchor : ∀ s,∀ x∈C s,∀ i,‖x-B i‖=1)
    (cross : ∀ x∈C false,∀ y∈C true,‖x-y‖=1) :
    False := by
  apply nonreflective_pairs_impossible dim B BU C large r pos (by linarith) short anchor cross
  intro x hx y hy ref
  let Z := pairTransversal B x y
  have U := pairTransversal_unit B x y BU (anchor false x hx) (anchor true y hy) (cross x hx y hy)
  apply reflected_large_class_impossible dim Z U ref (C false) hx (large false) r pos small (short false)
  · intro z hz j
    refine Fin.addCases (m:=4) (n:=2) (fun a => ?_) (fun b => ?_) j
    · simpa [Z,pairTransversal] using (anchor false z hz a).le
    · fin_cases b
      · change ‖z-x‖≤1
        by_cases q : z=x
        · simp [q]
        · rw [short false z hz x hx q]
          linarith
      · exact (cross z hz y hy).le
  · intro z hz j
    refine Fin.addCases (m:=4) (n:=2) (fun a => ?_) (fun b => ?_) j
    · intro _
      simpa [Z,pairTransversal] using anchor false z hz a
    · fin_cases b
      · intro q
        exact (q rfl).elim
      · intro _
        exact cross z hz y hy

end SWSixFiniteFM

end TruthMines.FewDistances.FiniteRatio
