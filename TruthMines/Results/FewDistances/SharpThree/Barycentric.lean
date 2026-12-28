module

public import Mathlib.LinearAlgebra.AffineSpace.Matrix
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TruthMines.Results.FewDistances.FiniteRatio.SlabGeometry

/-!
# A volume-maximal four-class chart and the affine restrictions on its omitted class.
-/

@[expose] public section

namespace TruthMines.FewDistances.FiniteRatio.SWFive


theorem affine_row_replace_formula
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : AffineBasis (Fin 4) ℝ E) (x : E) (j : Fin 4) :
    (A.toMatrix (Function.update (fun i : Fin 4=>B i) j x)).det =
      B.coord j x * (A.toMatrix B).det := by
  let M := A.toMatrix B
  have replace : A.toMatrix (Function.update (fun i : Fin 4=>B i) j x)=
      M.updateRow j (∑ k,(B.coord k x) • M k) := by
    ext i l
    change A.coord l (Function.update (fun i : Fin 4=>B i) j x i)=_
    by_cases H : i=j
    · subst i
      simp only [Function.update_self,Matrix.updateRow_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      have w := congrFun (A.toMatrix_vecMul_coords B x) l
      simpa [Matrix.vecMul, dotProduct,AffineBasis.coords,M] using w.symm
    · simp only [Function.update_of_ne H,Matrix.updateRow_ne H,M]
      rfl
  rw [replace,Matrix.det_updateRow_sum]
  rfl

structure TransversalMax {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (label : E→κ) (A B : AffineBasis (Fin 4) ℝ E) : Prop where
  inside : ∀ i,B i∈S
  label_injective : Function.Injective (label ∘ B)
  max : ∀ p : Fin 4→E, (∀ i,p i∈S) → Function.Injective (label ∘ p) →
    |(A.toMatrix p).det|≤|(A.toMatrix B).det|

private theorem replace_distinct_labels {E κ : Type*}
    (a : Fin 4→E) (label : E→κ) (inj : Function.Injective (label ∘ a))
    (x : E) (j : Fin 4) (miss : ∀ i,label x≠label (a i)) :
    Function.Injective (label ∘ Function.update a j x) := by
  intro k l H
  change label (Function.update a j x k)=label (Function.update a j x l) at H
  by_cases K : k=j
  · subst k
    by_contra! L
    rw [Function.update_self,Function.update_of_ne L.symm] at H
    exact miss l H
  · by_cases L : l=j
    · subst l
      simp only [Function.update_of_ne K,Function.update_self] at H
      exact (miss k H.symm).elim
    · exact inj (by simpa only [Function.comp_apply,Function.update_of_ne K,Function.update_of_ne L] using H)

theorem TransversalMax.cap
    {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset E} {label : E→κ} {A B : AffineBasis (Fin 4) ℝ E}
    (M : TransversalMax S label A B)
    (x : E) (hx : x∈S) (miss : ∀ i,label x≠label (B i)) (j : Fin 4) :
    |B.coord j x|≤1 := by
  let p : Fin 4→E := Function.update (fun i : Fin 4=>B i) j x
  have pm (i) : p i∈S := by
    by_cases H : i=j
    · simpa [p,H] using hx
    · simpa [p,Function.update_of_ne H] using M.inside i
  have h := M.max p pm (replace_distinct_labels _ label M.label_injective x j miss)
  change |(A.toMatrix (Function.update (fun i : Fin 4=>B i) j x)).det|≤_ at h
  rw [affine_row_replace_formula,abs_mul] at h
  have D : 0 < |(A.toMatrix B).det| := abs_pos.mpr
    ((isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (A.isUnit_toMatrix B))))
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) D

theorem TransversalMax.swap
    {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset E} {label : E→κ} {A B : AffineBasis (Fin 4) ℝ E}
    (M : TransversalMax S label A B)
    (x : E) (hx : x∈S) (miss : ∀ i,label x≠label (B i)) (j : Fin 4)
    (one : |B.coord j x|=1) :
    ∃ B' : AffineBasis (Fin 4) ℝ E, (∀ i,B' i=Function.update (fun i : Fin 4=>B i) j x i)
      ∧ TransversalMax S label A B' := by
  let p : Fin 4→E := Function.update (fun i : Fin 4=>B i) j x
  have pm (i) : p i∈S := by
    by_cases H : i=j
    · simpa [p,H] using hx
    · simpa [p,Function.update_of_ne H] using M.inside i
  have P : |(A.toMatrix p).det| = |(A.toMatrix B).det| := by
    dsimp [p]
    rw [affine_row_replace_formula,abs_mul,one,one_mul]
  have neB : (A.toMatrix B).det≠0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (A.isUnit_toMatrix B))
  have nep : (A.toMatrix p).det≠0 := by
    intro h
    exact neB (abs_eq_zero.mp (by simpa [h] using P.symm))
  have UP : IsUnit (A.toMatrix p) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nep)
  obtain ⟨ri,rs⟩ := (A.isUnit_toMatrix_iff p).mp UP
  let B' : AffineBasis (Fin 4) ℝ E := ⟨p,ri,rs⟩
  refine ⟨B',fun _=>rfl,pm,replace_distinct_labels _ label M.label_injective x j miss,?_⟩
  intro q qm qi
  change |(A.toMatrix q).det|≤|(A.toMatrix p).det|
  rw [P]
  exact M.max q qm qi

theorem maximal_transversal_exists
    {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (label : E→κ) (A : AffineBasis (Fin 4) ℝ E)
    (am : ∀ i,A i∈S) (ai : Function.Injective (label ∘ A)) :
    ∃ B : AffineBasis (Fin 4) ℝ E, TransversalMax S label A B := by
  classical
  let candidates : Finset (Fin 4 → S) := Finset.univ.filter (fun p => Function.Injective (fun j=>label (p j)))
  let av : Fin 4→S := fun j=>⟨A j,am j⟩
  have avm : av ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai⟩
  let D (p : Fin 4→S) := |(A.toMatrix (fun i=>(p i).val)).det|
  obtain ⟨R,rm,opt⟩ := Finset.exists_max_image candidates D ⟨av,avm⟩
  have d1 : D av=1 := by change |(A.toMatrix A).det|=1; simp
  have pos : 0<D R := by linarith [opt av avm]
  have detne : (A.toMatrix (fun i=>(R i).val)).det≠0 := fun h=>by simp [D,h] at pos
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detne)
  obtain ⟨ri,rs⟩ := (A.isUnit_toMatrix_iff (fun i=>(R i).val)).mp u
  let B : AffineBasis (Fin 4) ℝ E := ⟨fun i=>(R i).val,ri,rs⟩
  refine ⟨B,fun _=>(R _).property,(Finset.mem_filter.mp rm).2,?_⟩
  intro q qm qi
  let q' : Fin 4→S := fun j=>⟨q j,qm j⟩
  exact opt q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,qi⟩)


end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive

theorem nonnegative_coordinates_sum_of_column_dominance
    {ι : Type*} [Fintype ι] (e : ι → ι → ℝ) (d : ι → ℝ)
    (nonneg : ∀ i j, 0≤e i j)
    (col : ∀ j, ∑ i, e i j≤1)
    (rows : ∀ i,0≤d i+∑ j,e i j*d j) : 0≤∑ i,d i := by
  classical
  let N : Finset ι := Finset.univ.filter (fun i => d i<0)
  let P : Finset ι := Finset.univ.filter (fun i => ¬ d i<0)
  have plu : Disjoint N P := by
    refine Finset.disjoint_left.mpr ?_
    intro i a b
    simp [N,P] at a b
    exact (not_lt_of_ge b) a
  have all : N ∪ P=Finset.univ := by
    ext i
    by_cases H : d i<0 <;> simp [N,P,H,not_lt.mp]
  have part (g : ι→ℝ) : ∑ i,g i=(∑ i∈N,g i)+(∑ i∈P,g i) := by
    rw [←Finset.sum_union plu,all]
  have drop (i : ι) : (∑ j∈N,e i j*d j)≤0 := Finset.sum_nonpos (fun j J => by
    have h : d j<0 := (Finset.mem_filter.mp J).2
    exact mul_nonpos_of_nonneg_of_nonpos (nonneg _ _) h.le)
  have row (i : ι) : -d i≤∑ j∈P,e i j*d j := by
    have h:=rows i
    rw [part (fun j=>e i j*d j)] at h
    linarith [drop i]
  have cs (j : ι) : ∑ i∈N,e i j≤1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>nonneg i j)).trans (col j)
  have R := Finset.sum_le_sum (s:=N) (fun i _=>row i)
  rw [Finset.sum_comm] at R
  have S : (∑ j∈P,∑ i∈N,e i j*d j)≤∑ j∈P,d j := by
    refine Finset.sum_le_sum ?_
    intro j J
    rw [←Finset.sum_mul]
    have h : 0≤d j := not_lt.mp (Finset.mem_filter.mp J).2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (cs j) h
  rw [Finset.sum_neg_distrib] at R
  rw [part d]
  linarith [R.trans S]

theorem strict_column_dominance_eq_zero
    {ι : Type*} [Fintype ι] (e : ι→ι→ℝ) (d : ι→ℝ)
    (en : ∀ i j,0≤e i j) (col : ∀ j,∑ i,e i j<1)
    (rows : ∀ i,0≤d i+∑ j,e i j*d j) (mass : ∑ i,d i=0) :
    ∀ i,d i=0 := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i=>0<d i)
  let N : Finset ι := Finset.univ.filter (fun i=>¬0<d i)
  have dis : Disjoint N P := Finset.disjoint_left.mpr (fun i hn hp =>
    (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hp).2)
  have all : N ∪ P=Finset.univ := by
    ext i
    by_cases H : 0<d i <;> simp [N,P,H,not_lt.mp]
  have part (v : ι→ℝ) : ∑ i,v i=(∑ i∈N,v i)+(∑ i∈P,v i) := by
    rw [←Finset.sum_union dis,all]
  have none : P=∅ := by
    by_contra! px
    have ph := px
    have row (i : ι) : -d i≤∑ j∈P,e i j*d j := by
      have h:=rows i
      rw [part (fun j=>e i j*d j)] at h
      have h0 : (∑ j∈N,e i j*d j)≤0 := Finset.sum_nonpos (fun j J =>
        mul_nonpos_of_nonneg_of_nonpos (en _ _) (not_lt.mp (Finset.mem_filter.mp J).2))
      linarith
    have R := Finset.sum_le_sum (s:=N) (fun i _=>row i)
    rw [Finset.sum_comm,Finset.sum_neg_distrib] at R
    have S : (∑ j∈P,∑ i∈N,e i j*d j)<∑ j∈P,d j := by
      refine Finset.sum_lt_sum_of_nonempty ph ?_
      intro j J
      rw [←Finset.sum_mul]
      have hj : 0<d j := (Finset.mem_filter.mp J).2
      have c := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N)
        (fun i _ _=>en i j)).trans_lt (col j)
      simpa only [one_mul] using mul_lt_mul_of_pos_right c hj
    rw [part d] at mass
    linarith
  have h (i : ι) : d i≤0 := by
    apply not_lt.mp
    intro j
    have hi : i∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩
    simp [none] at hi
  intro i
  have t := Finset.single_le_sum (s:=Finset.univ) (fun j _ => neg_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib,mass,neg_zero] at t
  linarith [h i]

theorem apex_coordinate_sum_minimal
    {ι : Type*} [Fintype ι] (a b : ι→ℝ) (e : ι→ι→ℝ)
    (ap : ∀ i, 0<a i) (ad : ∑ i,a i ≥ (Fintype.card ι:ℝ)-1)
    (diag : ∀ i,e i i=0) (en : ∀ i j,0≤e i j)
    (rows : ∀ i,a i+∑ j,e i j*a j≤1)
    (trans : ∀ i,a i+∑ j,e i j*a j≤b i+∑ j,e i j*b j) :
    (∑ i,a i ≤ ∑ i,b i) ∧
      ((Fintype.card ι:ℝ)-1 < ∑ i,a i → (∑ i,a i)=(∑ i,b i) → a=b) := by
  classical
  have col (j : ι) : (∑ i,e i j)*a j≤(Fintype.card ι:ℝ)-1-(∑ i,a i)+a j := by
    have h (i : ι) : e i j*a j≤1-a i := by
      have g := Finset.single_le_sum (s:=Finset.univ)
        (fun k _=>mul_nonneg (en i k) (ap k).le) (Finset.mem_univ j)
      linarith [rows i]
    have S : ∑ i ∈ Finset.univ.erase j,e i j*a j≤∑ i∈Finset.univ.erase j,(1-a i) :=
      Finset.sum_le_sum (fun i _=>h i)
    have em := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i=>e i j*a j) (Finset.mem_univ j)
    have ea := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i=>1-a i) (Finset.mem_univ j)
    have sum1 : (∑ i : ι, (1-a i))=(Fintype.card ι:ℝ)-(∑ i,a i) := by simp [Finset.sum_sub_distrib]
    rw [sum1] at ea
    rw [diag j,zero_mul,add_zero] at em
    rw [Finset.sum_mul]
    linarith
  have R : ∀ i, 0≤(b i-a i)+∑ j,e i j*(b j-a j) := by
    intro i
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    linarith [trans i]
  have nc (j : ι) : ∑ i,e i j≤1 := by
    apply le_of_mul_le_mul_right _ (ap j)
    linarith [col j]
  refine ⟨?_,?_⟩
  · have h := nonnegative_coordinates_sum_of_column_dominance e (fun i=>b i-a i) en nc R
    rwa [Finset.sum_sub_distrib,sub_nonneg] at h
  · intro strong same
    have sc (j : ι) : ∑ i,e i j<1 := by
      apply lt_of_mul_lt_mul_right _ (ap j).le
      linarith [col j]
    have h := strict_column_dominance_eq_zero e (fun i=>b i-a i) en sc R (by
      rw [Finset.sum_sub_distrib,same,sub_self])
    ext i
    linarith [h i]


end TruthMines.FewDistances.FiniteRatio.SWFive


namespace TruthMines.FewDistances.FiniteRatio.SWFive

theorem apex_height_le_of_positive_anchor_weights
    (A B : Fin 3→ℝ) (t T : ℝ) (t0 : 0<t) (T0 : 0<T) (t1 : t≤1)
    (ma : ∑ i,A i=1+t) (mb : ∑ i,B i=1+T)
    (Apos : ∀ i, 0<A i)
    (support : ∀ j, ∃ a : ℝ, ∃ f : Fin 3→ℝ,
      0≤a ∧ (∀ k, 0≤f k ∧ f k≤1) ∧ f j=0 ∧
      (∑ k,A k*f k)-t*a=1 ∧ (∑ k,B k*f k)-T*a≤1) : T≤t ∧ (T=t → t<1 → A=B) := by
  classical
  choose a f ha hf fj fa fb using support
  let z (i : Fin 3) := A i/t
  let w (i : Fin 3) := B i/T
  let e (j k : Fin 3) := if j=k then 0 else 1-f j k
  have za (i : Fin 3) : 0<z i := div_pos (Apos i) t0
  have Z : ∑ i,z i=1+1/t := by
    simp only [z,←Finset.sum_div,ma]
    field_simp; ring
  have W : ∑ i,w i=1+1/T := by
    simp only [w,←Finset.sum_div,mb]
    field_simp; ring
  have E (j : Fin 3) (v : Fin 3→ℝ) :
      v j+∑ k,e j k*v k=(∑ k,v k)-(∑ k,v k*f j k) := by
    have one (k : Fin 3) : e j k*v k=(v k-v k*f j k)-(if j=k then v j else 0) := by
      by_cases H : j=k
      · subst k
        simp [e,fj]
      · simp [e,H]
        ring
    simp_rw [one,Finset.sum_sub_distrib]
    have sum : (∑ k : Fin 3, if j=k then v j else 0)=v j := by simp
    rw [sum]
    ring
  have EZ (j : Fin 3) : z j+∑ k,e j k*z k=1-a j := by
    rw [E,Z]
    have D : ∑ k,z k*f j k=(∑ k,A k*f j k)/t := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [z]
      ring
    rw [D]
    have J : (∑ k,A k*f j k)/t = 1/t+a j := by
      apply (div_eq_iff t0.ne').mpr
      rw [add_mul,div_mul_cancel₀ _ t0.ne']
      linarith [fa j]
    rw [J]
    ring
  have EW (j : Fin 3) : 1-a j≤w j+∑ k,e j k*w k := by
    rw [E,W]
    have D : ∑ k,w k*f j k=(∑ k,B k*f j k)/T := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [w]
      ring
    rw [D]
    have J : (∑ k,B k*f j k)/T ≤ 1/T+a j := by
      apply (div_le_iff₀ T0).2
      rw [add_mul,div_mul_cancel₀ _ T0.ne']
      linarith [fb j]
    linarith
  have math : 1≤1/t := (le_div_iff₀ t0).2 (by simpa only [one_mul] using t1)
  have minimal := apex_coordinate_sum_minimal z w e za
    (by rw [Z]; change (3:ℝ)-1≤1+1/t; linarith)
    (by intro i; simp [e])
    (by intro i j; by_cases h : i=j <;> simp [e,h,(hf i j).2])
    (fun j => (EZ j).le.trans (by linarith [ha j]))
    (fun j => (EZ j).le.trans (EW j))
  refine ⟨?_,?_⟩
  · have m := minimal.1
    rw [Z,W] at m
    exact (one_div_le_one_div t0 T0).mp (by linarith)
  · intro he ht
    have strong : 1<1/t := (lt_div_iff₀ t0).2 (by simpa only [one_mul] using ht)
    have H := minimal.2 (by rw [Z]; change (3:ℝ)-1<1+1/t; linarith) (by rw [Z,W,he])
    ext i
    have J := congrFun H i
    dsimp [z,w] at J
    rw [he] at J
    exact (div_left_inj' t0.ne').mp J

end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.FiniteRatio.SWSixAffine

noncomputable def ev {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (f : Fin 4→ℝ) (p : E) : ℝ :=
  ∑ i,B.coord i p*f i

theorem unit_support_on_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (S : Set E) (Bm : ∀ i,B i∈S)
    (diam : ∀ a∈S,∀ b∈S,‖a-b‖≤1)
    (p q : E) (hp : p∈S) (hq : q∈S) (d : ‖p-q‖=1) :
    ∃ f : Fin 4→ℝ, (∀ i,0≤f i ∧ f i≤1) ∧ ev B f p=1 ∧ ev B f q=0 ∧
      (∀ x∈S,0≤ev B f x ∧ ev B f x≤1) ∧
      (∀ x y,|ev B f x-ev B f y|≤‖x-y‖) := by
  obtain ⟨g,gn,gp⟩ := exists_dual_vector'' ℝ (p-q)
  have gp' : g p - g q=1 := by simpa [map_sub,d] using gp
  let f (i : Fin 4) := g (B i)-g q
  have c (x : E) : ev B f x = g x-g q := by
    simpa [ev,f,sub_eq_add_neg] using reconstruct_linear_form B x g.toLinearMap (-g q)
  have ab (x y : E) : |g x-g y|≤‖x-y‖ := by
    rw [←g.map_sub,←Real.norm_eq_abs]
    exact (g.le_opNorm (x-y)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right gn (norm_nonneg (x-y)))
  have all (x : E) (X : x∈S) : 0≤g x-g q ∧ g x-g q≤1 := by
    have U := (ab x q).trans (diam x X q hq)
    have L := (ab p x).trans (diam p hp x X)
    exact ⟨by linarith [(abs_le.mp L).2], (abs_le.mp U).2⟩
  refine ⟨f,fun i=>all _ (Bm i),by rw [c,gp'],by rw [c,sub_self],?_,?_⟩
  · intro x X; rw [c]; exact all x X
  · intro x y
    rw [c,c,show (g x-g q)-(g y-g q)=g x-g y by ring]
    exact ab x y

theorem ev_at_anchor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (f : Fin 4→ℝ) (j : Fin 4) :
    ev B f (B j)=f j := by
  rw [ev,Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

theorem coexistence_apex_height_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (S : Set E) (Bm : ∀ i,B i∈S)
    (diam : ∀ a∈S,∀ b∈S,‖a-b‖≤1)
    (x y : E) (hx : x∈S) (hy : y∈S)
    (long : ∀ j,‖x-B j‖=1)
    (i : Fin 4)
    (t0 : 0 < -B.coord i x) (T0 : 0 < -B.coord i y)
    (t1 : -B.coord i x ≤ 1)
    (other : ∀ j,j≠i→0<B.coord j x) :
    B.coord i x≤B.coord i y ∧
      (B.coord i x=B.coord i y → -B.coord i x<1 → x=y) := by
  let A (j : Fin 3) := B.coord (i.succAbove j) x
  let Q (j : Fin 3) := B.coord (i.succAbove j) y
  have ma : ∑ j,A j=1+(-B.coord i x) := by
    have h := B.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_succAbove _ i] at h
    dsimp [A]
    linarith
  have mb : ∑ j,Q j=1+(-B.coord i y) := by
    have h := B.sum_coord_apply_eq_one y
    rw [Fin.sum_univ_succAbove _ i] at h
    dsimp [Q]
    linarith
  have h := apex_height_le_of_positive_anchor_weights A Q (-B.coord i x) (-B.coord i y)
    t0 T0 t1 ma mb (fun j=>other _ (Fin.succAbove_ne i j)) (by
      intro j
      obtain ⟨f,F,X,J,forAll,_⟩ := unit_support_on_chart B S Bm diam x (B (i.succAbove j)) hx (Bm _) (long _)
      let g (k : Fin 3) := f (i.succAbove k)
      refine ⟨f i,g,(F i).1,fun k=>F _,?_,?_,?_⟩
      · rw [ev_at_anchor] at J
        exact J
      · rw [ev,Fin.sum_univ_succAbove _ i] at X
        dsimp [A,g]
        linarith
      · have Y := (forAll y hy).2
        rw [ev,Fin.sum_univ_succAbove _ i] at Y
        dsimp [Q,g]
        linarith)
  refine ⟨by linarith [h.1],?_⟩
  intro eq lt
  have w := h.2 (by rw [eq]) lt
  apply B.ext_elem
  intro j
  by_cases J : j=i
  · subst j; exact eq
  · obtain ⟨k,kk⟩ := Fin.exists_succAbove_eq J
    rw [←kk]
    exact congrFun w k

end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive

def Apex (a : Fin 4→ℝ) (i : Fin 4) : Prop :=
  (1/2 : ℝ)≤ -a i ∧ -a i≤1 ∧ ∀ j,j≠i → 1+a i≤a j ∧ a j≤ -a i

def Line (a : Fin 4→ℝ) (i j : Fin 4) : Prop :=
  i≠j ∧ a i<0 ∧ a j<0 ∧ a i+a j= -1 ∧ ∀ k,k≠i → k≠j → a k=1

theorem maximal_chart_territory
    (a : Fin 4→ℝ) (mass : ∑ i,a i=1) (cap : ∀ i,|a i|≤1)
    (support : ∀ j, ∃ f : Fin 4→ℝ, (∀ k, 0≤f k ∧ f k≤1) ∧ f j=0 ∧ ∑ k,a k*f k=1) :
    (∃ i,Apex a i) ∨ (∃ i j,Line a i j) := by
  classical
  let P : Finset (Fin 4) := Finset.univ.filter (fun i=>0<a i)
  let N : Finset (Fin 4) := Finset.univ.filter (fun i=>a i<0)
  have memP (i) : i∈P ↔ 0<a i := by simp [P]
  have memN (i) : i∈N ↔ a i<0 := by simp [N]
  have sep : Disjoint P N := by
    exact Finset.disjoint_left.mpr (fun i ha hb=>not_lt_of_ge ((memP i).mp ha).le ((memN i).mp hb))
  have sumP (f : Fin 4→ℝ) (F : ∀ i,a i≤0 → a i*f i≤0) :
      ∑ i,a i*f i ≤ ∑ i∈P,a i*f i := by
    have h := Finset.sum_nonpos (s:=Finset.univ \ P) (f:=fun i=>a i*f i) (fun i hi=>by
      have n : i∉P := (Finset.mem_sdiff.mp hi).2
      exact F i (by simpa [memP i] using n))
    have e := Finset.sum_sdiff (Finset.subset_univ P) (f:=fun i=>a i*f i)
    linarith
  have Ppos : P.Nonempty := by
    by_contra! h
    have he := h
    have H := sumP (fun _=>1) (fun i hi=>by simpa using hi)
    norm_num [he,mass] at H
  have rem (j : Fin 4) : 1≤∑ k∈P.erase j,a k := by
    obtain ⟨f,ff,fj,eq⟩ := support j
    have H := sumP f (fun i hi=>mul_nonpos_of_nonpos_of_nonneg hi (ff i).1)
    have eq' : ∑ k∈P,a k*f k=∑ k∈P.erase j,a k*f k := by
      by_cases J : j∈P
      · have h := Finset.sum_erase_add P (fun i=>a i*f i) J
        simpa [fj] using h.symm
      · simp [Finset.erase_eq_of_notMem J]
    rw [eq,eq'] at H
    exact H.trans (Finset.sum_le_sum (fun i hi=>by
      have ap := (memP i).mp (Finset.mem_of_mem_erase hi)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ff i).2 ap.le))
  have cardP : 2≤P.card := by
    obtain ⟨j,J⟩ := Ppos
    by_contra! h
    have hh : P.card=1 := by have := Finset.card_pos.mpr ⟨j,J⟩; omega
    have h0 : (P.erase j).card=0 := by simp [Finset.card_erase_of_mem J,hh]
    have z := rem j
    norm_num [Finset.card_eq_zero.mp h0] at z
  have cardN : N.card≤2 := by
    have h := Finset.card_le_univ (P ∪ N)
    rw [Finset.card_union_of_disjoint sep] at h
    simp at h
    omega
  have massPN : (∑ i∈P,a i)+(∑ i∈N,a i)=1 := by
    rw [←Finset.sum_union sep]
    have H : ∑ i∈P ∪ N,a i=∑ i : Fin 4,a i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have h' : i∉P ∧ i∉N := by simpa only [Finset.mem_union,not_or] using h
      have iP := not_lt.mp (fun h=>h'.1 ((memP i).mpr h))
      have iN := not_lt.mp (fun h=>h'.2 ((memN i).mpr h))
      linarith
    exact H.trans mass
  have Npos : N.Nonempty := by
    by_contra! h
    obtain ⟨j,J⟩ := Ppos
    have R := rem j
    have E := Finset.sum_erase_add P a J
    have p := (memP j).mp J
    rw [h,Finset.sum_empty,add_zero] at massPN
    linarith
  by_cases one : N.card=1
  · obtain ⟨i,Ni⟩ := Finset.card_eq_one.mp one
    have iN : a i<0 := (memN i).mp (by simp [Ni])
    have NN : ∀ j,j≠i → 0≤a j := by
      intro j h
      exact not_lt.mp (fun J=>h (by simpa [Ni] using (memN j).mpr J))
    have capj (j : Fin 4) (h : j≠i) : a j≤ -a i := by
      by_cases J : j∈P
      · have R := rem j
        have E := Finset.sum_erase_add P a J
        rw [Ni,Finset.sum_singleton] at massPN
        linarith
      · have n : a j≤0 := not_lt.mp (fun p=>J ((memP j).mpr p))
        linarith
    have sN : ∑ j∈Finset.univ.erase i,a j=1-a i := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) a (Finset.mem_univ i)
      linarith
    have cnt : (Finset.univ.erase i).card=3 := by simp
    have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (g:=fun _ => -a i)
      (fun j J=>capj j (Finset.ne_of_mem_erase J))
    rw [sN,Finset.sum_const,cnt,nsmul_eq_mul] at H
    norm_num at H
    have ai := (abs_le.mp (cap i)).1
    left
    refine ⟨i,by linarith,by linarith,?_⟩
    intro j ji
    refine ⟨?_,capj j ji⟩
    have J : j∈Finset.univ.erase i := by simp [ji]
    have S := Finset.sum_erase_add (Finset.univ.erase i) a J
    have T : ((Finset.univ.erase i).erase j).card=2 := by
      rw [Finset.card_erase_of_mem J,cnt]
    have H2 := Finset.sum_le_sum (s:=(Finset.univ.erase i).erase j) (g:=fun _=> -a i)
      (fun k K=>capj k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase K)))
    rw [Finset.sum_const,T,nsmul_eq_mul] at H2
    rw [sN] at S
    norm_num at H2
    linarith
  · have CN : N.card=2 := by have := Finset.card_pos.mpr Npos; omega
    have cardU := Finset.card_le_univ (P ∪ N)
    rw [Finset.card_union_of_disjoint sep,CN] at cardU
    simp at cardU
    have CP : P.card=2 := by omega
    have U : P ∪ N=Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint sep,CN,CP]
      decide
    have po (j : Fin 4) (J : j∈P) : a j=1 := by
      have E := Finset.card_erase_of_mem J
      rw [CP] at E
      obtain ⟨k,K⟩ := Finset.card_eq_one.mp E
      have kn : k≠j := Finset.ne_of_mem_erase (by rw [K]; simp)
      have kP : k∈P := Finset.mem_of_mem_erase (by rw [K]; simp)
      have Jc : (P.erase k).card=1 := by rw [Finset.card_erase_of_mem kP,CP]
      obtain ⟨l,L⟩ := Finset.card_eq_one.mp Jc
      have jM : j∈P.erase k := Finset.mem_erase.mpr ⟨kn.symm,J⟩
      rw [L] at jM
      have jL := Finset.mem_singleton.mp jM
      have JJ : P.erase k={j} := by simpa [←jL] using L
      have h := rem k
      rw [JJ,Finset.sum_singleton] at h
      exact le_antisymm (abs_le.mp (cap j)).2 h
    have p2 : ∑ k∈P,a k=2 := by
      rw [Finset.sum_congr rfl (fun k hk=>po k hk)]
      simp [CP]
    obtain ⟨i,j,ij,ijN⟩ := Finset.card_eq_two.mp CN
    have iN : i∈N := by simp [ijN]
    have jN : j∈N := by simp [ijN]
    rw [p2,ijN,Finset.sum_insert (by simp [ij]),Finset.sum_singleton] at massPN
    right
    refine ⟨i,j,ij,(memN i).mp iN,(memN j).mp jN,by linarith,?_⟩
    intro k ki kj
    apply po
    have h : k∈P ∪ N := by rw [U]; simp
    simpa [ijN,ki,kj] using h

end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive

theorem distinct_fills_four (i j k l : Fin 4)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    ({i,j,k,l} : Finset (Fin 4))=Finset.univ := by
  apply Finset.eq_univ_of_card
  simp [Finset.card_insert_of_notMem,ij,ik,il,jk,jl,kl]

theorem sum_four (a : Fin 4→ℝ) (i j k l : Fin 4)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    ∑ i,a i=a i+a j+a k+a l := by
  rw [←distinct_fills_four i j k l ij ik il jk jl kl]
  repeat' rw [Finset.sum_insert (by simp [ij,ik,il,jk,jl,kl])]
  simp
  ring

theorem two_others (i j : Fin 4) (ij : i≠j) :
    ∃ k l : Fin 4, i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by
  have h : ∀ i j : Fin 4, i≠j → ∃ k l : Fin 4, i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by decide
  exact h i j ij

theorem fourth_other (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ l : Fin 4, i≠l ∧ j≠l ∧ k≠l := by
  have h : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → ∃ l : Fin 4, i≠l ∧ j≠l ∧ k≠l := by decide
  exact h i j k ij ik jk

theorem apex_zone_separation
    (a b f : Fin 4→ℝ) (i j : Fin 4) (ij : i≠j)
    (ma : ∑ k,a k=1)
    (A : Apex a i) (B : Apex b j)
    (F : ∀ k,0≤f k ∧ f k≤1) (fi : f i=0) (fj : f j=1) :
    1/2 ≤ ∑ k,(a k-b k)*f k := by
  obtain ⟨k,l,ik,il,jk,jl,kl⟩ := two_others i j ij
  rw [sum_four a i j k l ij ik il jk jl kl] at ma
  rw [sum_four _ i j k l ij ik il jk jl kl,fi,fj,mul_zero,mul_one,zero_add]
  obtain ⟨A1,A2,A3⟩ := A
  obtain ⟨B1,B2,B3⟩ := B
  have ak := A3 k ik.symm
  have al := A3 l il.symm
  have aj := A3 j ij.symm
  have bk := B3 k jk.symm
  have bl := B3 l jl.symm
  have bi := B3 i ij
  rcases le_total 0 (a k-b k) with hk|hk <;> rcases le_total 0 (a l-b l) with hl|hl
  · linarith [mul_nonneg hk (F k).1,mul_nonneg hl (F l).1]
  · linarith [mul_nonneg hk (F k).1,mul_le_mul_of_nonpos_left (F l).2 hl]
  · linarith [mul_le_mul_of_nonpos_left (F k).2 hk,mul_nonneg hl (F l).1]
  · linarith [mul_le_mul_of_nonpos_left (F k).2 hk,mul_le_mul_of_nonpos_left (F l).2 hl]

theorem line_unrelated_apex_separation
    (a b f : Fin 4→ℝ) (i j m : Fin 4) (mi : m≠i) (mj : m≠j)
    (ma : ∑ k,a k=1)
    (A : Apex a m) (B : Line b i j)
    (F : ∀ k,0≤f k ∧ f k≤1) (fm : f m=0) (fi : f i=1) :
    -b i ≤ ∑ k,(a k-b k)*f k := by
  obtain ⟨ij,bi,bj,bij,B⟩ := B
  obtain ⟨l,il,jl,ml⟩ := fourth_other i j m ij mi.symm mj.symm
  rw [sum_four a i j m l ij mi.symm il mj.symm jl ml] at ma
  rw [sum_four _ i j m l ij mi.symm il mj.symm jl ml,fi,fm,mul_zero,mul_one,add_zero]
  have al := A.2.2 l ml.symm
  have aj := A.2.2 j mj.symm
  have ai := A.2.2 i mi.symm
  have la : a l≤1 := al.2.trans A.2.1
  rw [B l il.symm jl.symm]
  linarith [mul_nonneg (show 0≤a j-b j by linarith [A.2.1]) (F j).1,
    mul_le_mul_of_nonpos_left (F l).2 (sub_nonpos.mpr la)]

theorem line_exposes_coordinates
    (a f : Fin 4→ℝ) (i j k l : Fin 4) (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (A : Line a i j) (F : ∀ k,0≤f k ∧ f k≤1)
    (fl : f l=0) (unit : ∑ k,a k*f k=1) :
    ∀ s,f s=(if s=k then 1 else 0) := by
  rcases A with ⟨ij',ai,aj,_,ones⟩
  rw [sum_four _ i j k l ij ik il jk jl kl,fl,mul_zero,add_zero,
    ones k ik.symm jk.symm,one_mul] at unit
  have ni := mul_nonpos_of_nonpos_of_nonneg ai.le (F i).1
  have nj := mul_nonpos_of_nonpos_of_nonneg aj.le (F j).1
  have i0 : f i=0 := by
    by_contra h
    have H := mul_neg_of_neg_of_pos ai (lt_of_le_of_ne (F i).1 (Ne.symm h))
    linarith [(F k).2]
  have j0 : f j=0 := by
    by_contra h
    have H := mul_neg_of_neg_of_pos aj (lt_of_le_of_ne (F j).1 (Ne.symm h))
    linarith [(F k).2]
  have k1 : f k=1 := by simpa [i0,j0] using unit
  intro s
  have M : s∈({i,j,k,l} : Finset (Fin 4)) := by
    rw [distinct_fills_four i j k l ij ik il jk jl kl]
    simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at M
  rcases M with rfl|rfl|rfl|rfl <;> simp [i0,j0,k1,fl,ik,jk,kl.symm]

theorem apex_line_locks_at_outer_rays
    (a b f : Fin 4→ℝ) (i j k l : Fin 4) (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (A : Apex a i) (B : Line b i j)
    (F : ∀ k,0≤f k ∧ f k≤1) (fj : f j=0)
    (fa : ∑ k,a k*f k=1) (fb : ∑ k,b k*f k≤1) :
    a i= -1 ∧ (a k=1 ∨ a l=1) := by
  rw [sum_four _ i j k l ij ik il jk jl kl,fj,mul_zero,add_zero] at fa fb
  rw [B.2.2.2.2 k ik.symm jk.symm,B.2.2.2.2 l il.symm jl.symm,one_mul,one_mul] at fb
  have sum := (mul_le_mul_of_nonneg_right (A.2.2 k ik.symm).2 (F k).1)
  have sum' := (mul_le_mul_of_nonneg_right (A.2.2 l il.symm).2 (F l).1)
  have big : 1 ≤ (-a i)*(f k+f l-f i) := by nlinarith
  have hi : f k+f l-f i≤1 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (show -b i-1≤0 by linarith [B.2.2.2.1,B.2.2.1]) (F i).1]
  have Ai : a i= -1 := by
    have t := mul_le_mul_of_nonneg_left hi (by linarith [A.1] : 0≤ -a i)
    linarith [A.2.1]
  have bind : f i=0 := by
    by_contra h
    have h' := mul_neg_of_neg_of_pos (show -b i-1<0 by linarith [B.2.2.2.1,B.2.2.1])
      (lt_of_le_of_ne (F i).1 (Ne.symm h))
    nlinarith
  refine ⟨Ai,?_⟩
  by_contra! h
  have hk := lt_of_le_of_ne ((A.2.2 k ik.symm).2.trans A.2.1) h.1
  have hl := lt_of_le_of_ne ((A.2.2 l il.symm).2.trans A.2.1) h.2
  have q : 0<f k ∨ 0<f l := by
    by_contra! H
    nlinarith [show f k=0 by linarith [(F k).1], show f l=0 by linarith [(F l).1]]
  rcases q with q|q
  · nlinarith [mul_lt_mul_of_pos_right hk q]
  · nlinarith [mul_lt_mul_of_pos_right hl q]


end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.LargeRatio.SWSixGeometry

structure ChartFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (S C : Finset E) (r : ℝ) : Prop where
  rp : 0<r
  rs : r<1/2
  subset : C⊆S
  bm : ∀ i,B i∈S
  diam : ∀ a∈S,∀ b∈S,‖a-b‖≤1
  bl : ∀ i j,i≠j→‖B i-B j‖=1
  long : ∀ x∈C,∀ i,‖x-B i‖=1
  short : ∀ x∈C,∀ y∈C,x≠y→‖x-y‖=r
  cap : ∀ x∈C,∀ i,|B.coord i x|≤1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E} {r : ℝ}

theorem ChartFrame.long_anchor_support (h : ChartFrame B S C r)
    {x : E} (hx : x∈C) (j : Fin 4) :
    ∃ f : Fin 4→ℝ, (∀ i,0≤f i ∧ f i≤1) ∧ ev B f x=1 ∧ f j=0 ∧
      (∀ p∈S,0≤ev B f p ∧ ev B f p≤1) ∧ (∀ p q,|ev B f p-ev B f q|≤‖p-q‖) := by
  obtain ⟨f,F,X,J,ss,lip⟩ := unit_support_on_chart B (S : Set E) h.bm h.diam x (B j)
    (h.subset hx) (h.bm _) (h.long x hx j)
  rw [ev_at_anchor] at J
  exact ⟨f,F,X,J,ss,lip⟩

theorem ChartFrame.territory (h : ChartFrame B S C r) {x : E} (hx : x∈C) :
    (∃ i,Apex (fun k=>B.coord k x) i) ∨ (∃ i j,Line (fun k=>B.coord k x) i j) := by
  apply maximal_chart_territory _ (B.sum_coord_apply_eq_one x) (h.cap x hx)
  intro j
  obtain ⟨f,F,X,J,_,_⟩ := h.long_anchor_support hx j
  exact ⟨f,F,J,X⟩

theorem ChartFrame.apex_same_index (h : ChartFrame B S C r)
    {x y : E} (hx : x∈C) (hy : y∈C) {i j : Fin 4}
    (A : Apex (fun k=>B.coord k x) i) (D : Apex (fun k=>B.coord k y) j) : i=j := by
  by_contra! ij
  obtain ⟨f,F,J,I,_,lip⟩ := unit_support_on_chart B (S : Set E) h.bm h.diam _ _
    (h.bm j) (h.bm i) (h.bl j i ij.symm)
  rw [ev_at_anchor] at I J
  have H := apex_zone_separation (fun k=>B.coord k x) (fun k=>B.coord k y) f i j ij
    (B.sum_coord_apply_eq_one x) A D F I J
  simp_rw [sub_mul,Finset.sum_sub_distrib] at H
  have L := (le_abs_self _).trans (lip x y)
  change 1/2 ≤ ev B f x-ev B f y at H
  have X : x≠y := by
    intro eq
    rw [eq,sub_self] at H
    linarith
  rw [h.short x hx y hy X] at L
  linarith [h.rs]

theorem ChartFrame.apex_meets_line_only_at_related_index (h : ChartFrame B S C r)
    {x y : E} (hx : x∈C) (hy : y∈C) {i j k : Fin 4}
    (A : Apex (fun s=>B.coord s x) k) (D : Line (fun s=>B.coord s y) i j) :
    k=i ∨ k=j := by
  by_contra! N
  have L (l : Fin 4) (L : l=i ∨ l=j) : -B.coord l y ≤ r := by
    obtain ⟨f,F,J,I,_,lip⟩ := unit_support_on_chart B (S : Set E) h.bm h.diam _ _
      (h.bm l) (h.bm k) (h.bl l k (by rcases L with rfl|rfl; exact N.1.symm; exact N.2.symm))
    rw [ev_at_anchor] at I J
    have Q : -B.coord l y≤ ∑ s,(B.coord s x-B.coord s y)*f s := by
      rcases L with Li|Lj
      · rw [Li] at J ⊢
        exact line_unrelated_apex_separation _ _ f i j k N.1 N.2 (B.sum_coord_apply_eq_one x) A D F I J
      · rw [Lj] at J ⊢
        have D' : Line (fun s=>B.coord s y) j i := ⟨D.1.symm,D.2.2.1,D.2.1,by linarith [D.2.2.2.1],
          fun s A C=>D.2.2.2.2 _ C A⟩
        exact line_unrelated_apex_separation _ _ f j i k N.2 N.1 (B.sum_coord_apply_eq_one x) A D' F I J
    simp_rw [sub_mul,Finset.sum_sub_distrib] at Q
    change -B.coord l y≤ev B f x-ev B f y at Q
    have ne : x≠y := fun H=>by rw [H,sub_self] at Q; rcases L with rfl|rfl <;>
      linarith [D.2.1,D.2.2.1]
    exact Q.trans ((le_abs_self _).trans ((lip x y).trans_eq (h.short x hx y hy ne)))
  linarith [L i (Or.inl rfl),L j (Or.inr rfl),D.2.2.2.1,h.rs]

theorem ChartFrame.line_forces_nonnegative_coordinate (h : ChartFrame B S C r)
    {p : E} (hp : p∈C) {i j k l : Fin 4}
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (P : Line (fun s=>B.coord s p) i j) :
    (∀ y∈S, 0≤B.coord k y ∧ B.coord k y≤1) ∧
      (∀ x y,|B.coord k x-B.coord k y|≤‖x-y‖) := by
  obtain ⟨f,F,X,J,ss,lip⟩ := h.long_anchor_support hp l
  have ex := line_exposes_coordinates _ f i j k l ij ik il jk jl kl P F J X
  have q (y : E) : ev B f y=B.coord k y := by
    simp only [ev,ex,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact ⟨fun y Y=>by simpa only [q] using ss y Y,fun x y=>by simpa only [q] using lip x y⟩

theorem ChartFrame.line_members_same_negative_pair (h : ChartFrame B S C r)
    {p q : E} (hp : p∈C) (hq : q∈C) {i j : Fin 4} (P : Line (fun s=>B.coord s p) i j)
    {I J : Fin 4} (Q : Line (fun s=>B.coord s q) I J) :
    Line (fun s=>B.coord s q) i j := by
  obtain ⟨k,l,ik,il,jk,jl,kl⟩ := two_others i j P.1
  have kpos := ((h.line_forces_nonnegative_coordinate hp P.1 ik il jk jl kl P).1 q (h.subset hq)).1
  have lpos := ((h.line_forces_nonnegative_coordinate hp P.1 il ik jl jk kl.symm P).1 q (h.subset hq)).1
  have e (s : Fin 4) (neg : B.coord s q<0) : s=i ∨ s=j := by
    have M : s∈({i,j,k,l} : Finset (Fin 4)) := by
      rw [distinct_fills_four i j k l P.1 ik il jk jl kl]
      simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at M
    rcases M with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · linarith
    · linarith
  rcases e I Q.2.1 with rfl|rfl <;> rcases e J Q.2.2.1 with rfl|rfl
  · exact (Q.1 rfl).elim
  · exact Q
  · exact ⟨Q.1.symm,Q.2.2.1,Q.2.1,by linarith [Q.2.2.2.1],fun s A C=>Q.2.2.2.2 _ C A⟩
  · exact (Q.1 rfl).elim

end TruthMines.FewDistances.FiniteRatio.SWFive
