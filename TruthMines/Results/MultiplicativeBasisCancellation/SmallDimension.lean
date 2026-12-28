/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

open Module Finset
open scoped Classical

noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem pair_has (μ : BilinearProduct ℂ V) (hV : finrank ℂ V=2)
    (v : Fin 2 → V) (hv : LinearIndependent ℂ v)
    (h : ∀ i j : Fin 2, ∃ (k : Fin 2) (c : ℂ), μ (v i) (v j)=c • v k) :
    HasMultiplicativeBasis μ := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simpa using hV.symm)
  exact ⟨Fin 2,inferInstance,b,by simpa [b] using h⟩

private theorem one_or_zero_has (μ : BilinearProduct ℂ V) (hV : finrank ℂ V≤1) :
    HasMultiplicativeBasis μ := by
  let b := Module.finBasis ℂ V
  refine ⟨Fin (finrank ℂ V),inferInstance,b,?_⟩
  intro i j
  have huniq : ∀ k : Fin (finrank ℂ V), k=i := fun k => Fin.ext (by omega)
  have he := b.sum_repr (μ (b i) (b j))
  refine ⟨i,b.repr (μ (b i) (b j)) i,?_⟩
  calc
    _ = ∑ k,b.repr (μ (b i) (b j)) k • b k := he.symm
    _ = _ := Finset.sum_eq_single i (fun k _ hki => (hki (huniq k)).elim) (by simp)

private abbrev MB3 (μ : BilinearProduct ℂ V) (b : Basis (Fin 3) ℂ (V × ℂ)) :=
  ∀ (i j : Fin 3), ∃ (k : Fin 3) (c : ℂ),
    directProduct μ (scalarProduct ℂ) (b i) (b j)=c • b k

private def coef (b : Basis (Fin 3) ℂ (V × ℂ)) (i : Fin 3) : ℂ :=
  b.repr (0,1) i

private theorem coef_sum (b : Basis (Fin 3) ℂ (V × ℂ)) :
    ∑ i,coef b i • (b i).1=0 := by
  have h := congrArg (LinearMap.fst ℂ V ℂ) (b.sum_repr (0,1))
  simpa only [coef,map_sum,map_smul,LinearMap.fst_apply] using h

private theorem coef_scalar_sum (b : Basis (Fin 3) ℂ (V × ℂ)) :
    ∑ i,coef b i*(b i).2=1 := by
  have h := congrArg (LinearMap.snd ℂ V ℂ) (b.sum_repr (0,1))
  simpa only [coef,map_sum,map_smul,smul_eq_mul,LinearMap.snd_apply] using h

private theorem three_sum {M : Type} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∑ a,f a=f i+f j+f k := by
  have h : ({i,j,k} : Finset (Fin 3))=univ := by
    ext a
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,iff_true]
    omega
  rw [← h,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  · ac_rfl
  · simpa using hjk
  · simp [hij,hik]

private theorem projection_pair_independent (b : Basis (Fin 3) ℂ (V × ℂ))
    {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hk : coef b k≠0) :
    LinearIndependent ℂ (![ (b i).1,(b j).1 ] : Fin 2 → V) := by
  rw [linearIndependent_fin2]
  constructor
  · change (b j).1≠0
    intro hz
    have he : b j=(b j).2 • ((0,1) : V × ℂ) := by ext <;> simp [hz,smul_eq_mul]
    have h := congrArg (fun v => b.repr v k) he
    rw [map_smul,Finsupp.smul_apply] at h
    simp [Basis.repr_self,Finsupp.single_apply,hjk,hjk.symm,coef,smul_eq_mul] at h
    have hzero : (b j).2=0 := h.resolve_right hk
    exact b.ne_zero j (by ext <;> simp [hz,hzero])
  · intro a he
    change a • (b j).1=(b i).1 at he
    have hf : b i-a • b j=((b i).2-a*(b j).2) • ((0,1) : V × ℂ) := by
      ext <;> simp [he,smul_eq_mul]
    have h := congrArg (fun v => b.repr v k) hf
    rw [map_sub,map_smul,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply] at h
    simp [Basis.repr_self,Finsupp.single_apply,hik,hik.symm,hjk,hjk.symm,coef,smul_eq_mul] at h
    have hzero : (b i).2-a*(b j).2=0 := h.resolve_right hk
    have hb := congrArg (fun v => b.repr v i) hf
    simp [Basis.repr_self,Finsupp.single_apply,hij,hij.symm,hzero] at hb

private theorem projected_target (μ : BilinearProduct ℂ V)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b) (i j : Fin 3) :
    ∃ (k : Fin 3) (c : ℂ), μ (b i).1 (b j).1=c • (b k).1 := by
  obtain ⟨k,c,hk⟩ := hM i j
  exact ⟨k,c,congrArg Prod.fst hk⟩

private theorem sparse_coef_cancel (μ : BilinearProduct ℂ V) (hV : finrank ℂ V=2)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b)
    (i : Fin 3) (hi : coef b i=0) : HasMultiplicativeBasis μ := by
  have h : ∃ k, coef b k≠0 := by
    by_contra! h
    have he := coef_scalar_sum b
    simp [h] at he
  obtain ⟨k,hk⟩ := h
  have hik : i≠k := fun hz => hk (by simpa [hz] using hi)
  have hex : ∃ j : Fin 3, i≠j ∧ j≠k := by
    fin_cases i <;> fin_cases k <;> first
      | exact (hik rfl).elim
      | exact ⟨0,by decide,by decide⟩
      | exact ⟨1,by decide,by decide⟩
      | exact ⟨2,by decide,by decide⟩
  obtain ⟨j,hij,hjk⟩ := hex
  have hspan : (b k).1=(-(coef b j)/(coef b k)) • (b j).1 := by
    have hsum := coef_sum b
    rw [three_sum _ hij hik hjk,hi,zero_smul,zero_add] at hsum
    have he : coef b k • (b k).1= -(coef b j) • (b j).1 := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hsum
    calc
      (b k).1=(coef b k)⁻¹ • (coef b k • (b k).1) := by
        rw [smul_smul,inv_mul_cancel₀ hk,one_smul]
      _ = _ := by rw [he,smul_smul,div_eq_mul_inv,mul_comm]
  let v : Fin 2 → V := ![(b i).1,(b j).1]
  have hvc : ∀ a : Fin 3, ∃ (n : Fin 2) (c : ℂ), (b a).1=c • v n := by
    intro a
    have ha : a=i ∨ a=j ∨ a=k := by omega
    rcases ha with rfl | rfl | rfl
    · exact ⟨0,1,by simp [v]⟩
    · exact ⟨1,1,by simp [v]⟩
    · exact ⟨1,_,hspan⟩
  apply pair_has μ hV v (projection_pair_independent b hij hik hjk hk)
  intro a d
  have he : ∃ (l n : Fin 3), v a=(b l).1 ∧ v d=(b n).1 := by
    fin_cases a <;> fin_cases d
    · exact ⟨i,i,rfl,rfl⟩
    · exact ⟨i,j,rfl,rfl⟩
    · exact ⟨j,i,rfl,rfl⟩
    · exact ⟨j,j,rfl,rfl⟩
  obtain ⟨l,n,hl,hn⟩ := he
  obtain ⟨t,c,ht⟩ := projected_target μ b hM l n
  obtain ⟨u,a,hu⟩ := hvc t
  exact ⟨u,c*a,by rw [hl,hn,ht,hu,smul_smul]⟩

private theorem normalized_basis (μ : BilinearProduct ℂ V)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b) :
    ∃ b' : Basis (Fin 3) ℂ (V × ℂ), MB3 μ b' ∧ ∀ i,(b' i).2=0 ∨ (b' i).2=1 := by
  let a (i : Fin 3) : ℂˣ := if h : (b i).2=0 then 1
    else (Units.mk0 (b i).2 h)⁻¹
  let b' := b.unitsSMul a
  have hbe (i : Fin 3) : b' i=(a i : ℂ) • b i := by
    rw [show b'=b.unitsSMul a from rfl,Basis.unitsSMul_apply]
    rfl
  refine ⟨b',?_,?_⟩
  · intro i j
    obtain ⟨k,c,hk⟩ := hM i j
    refine ⟨k,(a i : ℂ)*(a j : ℂ)*c/(a k : ℂ),?_⟩
    rw [hbe,hbe,hbe]
    change directProduct μ (scalarProduct ℂ) ((a i : ℂ) • b i) ((a j : ℂ) • b j)=_
    rw [map_smul (directProduct μ (scalarProduct ℂ)),LinearMap.smul_apply,map_smul,hk,smul_smul,smul_smul,smul_smul]
    congr 1
    rw [div_mul_cancel₀ _ (Units.ne_zero _)]
  · intro i
    rw [hbe]
    by_cases hi : (b i).2=0
    · exact Or.inl (by simp [hi])
    · exact Or.inr (by simp [a,hi,smul_eq_mul])

private theorem pure_pair_cancel (μ : BilinearProduct ℂ V) (hV : finrank ℂ V=2)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b)
    (i j : Fin 3) (hij : i≠j) (hi : (b i).2=0) (hj : (b j).2=0)
    (hc : ∀ k, coef b k≠0) : HasMultiplicativeBasis μ := by
  have hex : ∃ k : Fin 3, i≠k ∧ j≠k := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact ⟨0,by decide,by decide⟩
      | exact ⟨1,by decide,by decide⟩
      | exact ⟨2,by decide,by decide⟩
  obtain ⟨k,hik,hjk⟩ := hex
  have hk : (b k).2≠0 := by
    intro hz
    have he := coef_scalar_sum b
    rw [three_sum _ hij hik hjk,hi,hj,hz] at he
    simp at he
  let v : Fin 2 → V := ![(b i).1,(b j).1]
  apply pair_has μ hV v (projection_pair_independent b hij hik hjk (hc k))
  intro a d
  have he : ∃ (l n : Fin 3), v a=(b l).1 ∧ v d=(b n).1 ∧ (b l).2=0 ∧ (b n).2=0 := by
    fin_cases a <;> fin_cases d
    · exact ⟨i,i,rfl,rfl,hi,hi⟩
    · exact ⟨i,j,rfl,rfl,hi,hj⟩
    · exact ⟨j,i,rfl,rfl,hj,hi⟩
    · exact ⟨j,j,rfl,rfl,hj,hj⟩
  obtain ⟨l,n,hl,hn,hl',hn'⟩ := he
  obtain ⟨t,c,ht⟩ := hM l n
  have he1 : μ (b l).1 (b n).1=c • (b t).1 := congrArg Prod.fst ht
  have he2 : 0=c*(b t).2 := by simpa [hl',hn',smul_eq_mul] using congrArg Prod.snd ht
  have ha : t=i ∨ t=j ∨ t=k := by omega
  rcases ha with rfl | rfl | rfl
  · exact ⟨0,c,by rw [hl,hn,he1]; rfl⟩
  · exact ⟨1,c,by rw [hl,hn,he1]; rfl⟩
  · have hz := (mul_eq_zero.mp he2.symm).resolve_right hk
    exact ⟨0,0,by rw [hl,hn,he1,hz,zero_smul,zero_smul]⟩

private theorem single_pure_cancel (μ : BilinearProduct ℂ V) (hV : finrank ℂ V=2)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : (b i).2=0) (hj : (b j).2=1) (hk : (b k).2=1) :
    HasMultiplicativeBasis μ := by
  let d := (b k).1-(b j).1
  let v : Fin 2 → V := ![(b i).1,d]
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_fin2]
    constructor
    · change (b k).1-(b j).1≠0
      intro hz
      have he : b k=b j := Prod.ext (sub_eq_zero.mp hz) (hk.trans hj.symm)
      exact hjk (b.injective he).symm
    · intro a he
      change a • ((b k).1-(b j).1)=(b i).1 at he
      have hf : a • (b k-b j)=b i := by
        apply Prod.ext
        · exact he
        · simp [hj,hk,hi]
      have hh := congrArg (fun x => b.repr x i) hf
      simp [Basis.repr_self,Finsupp.single_apply,hik,hik.symm,hij,hij.symm,smul_eq_mul] at hh
  have hleft (u : Fin 3) : ∃ c : ℂ, μ (b i).1 (b u).1=c • (b i).1 := by
    obtain ⟨t,c,ht⟩ := hM i u
    have h0 := congrArg Prod.fst ht
    have h1 : 0=c*(b t).2 := by simpa [hi,smul_eq_mul] using congrArg Prod.snd ht
    have he : t=i ∨ t=j ∨ t=k := by omega
    rcases he with rfl | rfl | rfl
    · exact ⟨c,h0⟩
    · have hz : c=0 := by simpa [hj] using h1.symm
      exact ⟨0,by simpa [hz] using h0⟩
    · have hz : c=0 := by simpa [hk] using h1.symm
      exact ⟨0,by simpa [hz] using h0⟩
  have hright (u : Fin 3) : ∃ c : ℂ, μ (b u).1 (b i).1=c • (b i).1 := by
    obtain ⟨t,c,ht⟩ := hM u i
    have h0 := congrArg Prod.fst ht
    have h1 : 0=c*(b t).2 := by simpa [hi,smul_eq_mul] using congrArg Prod.snd ht
    have he : t=i ∨ t=j ∨ t=k := by omega
    rcases he with rfl | rfl | rfl
    · exact ⟨c,h0⟩
    · have hz : c=0 := by simpa [hj] using h1.symm
      exact ⟨0,by simpa [hz] using h0⟩
    · have hz : c=0 := by simpa [hk] using h1.symm
      exact ⟨0,by simpa [hz] using h0⟩
  have hmixed (u t : Fin 3) (hu : (b u).2=1) (ht : (b t).2=1) :
      ∃ a : ℂ, μ (b u).1 (b t).1=(b j).1+a • d := by
    obtain ⟨r,c,hr⟩ := hM u t
    have he := congrArg Prod.fst hr
    have h1 : 1=c*(b r).2 := by simpa [hu,ht,smul_eq_mul] using congrArg Prod.snd hr
    have hcases : r=i ∨ r=j ∨ r=k := by omega
    rcases hcases with rfl | rfl | rfl
    · simp [hi] at h1
    · have hc : c=1 := by simpa [hj] using h1.symm
      exact ⟨0,by simpa [hc] using he⟩
    · have hc : c=1 := by simpa [hk] using h1.symm
      refine ⟨1,?_⟩
      simp [d,hc] at he ⊢
      rw [he]
  apply pair_has μ hV v hv
  intro a t
  fin_cases a <;> fin_cases t
  · obtain ⟨c,hc⟩ := hleft i
    exact ⟨0,c,hc⟩
  · obtain ⟨c,hc⟩ := hleft k
    obtain ⟨a,ha⟩ := hleft j
    refine ⟨0,c-a,?_⟩
    change μ (b i).1 ((b k).1-(b j).1)=(c-a) • (b i).1
    rw [map_sub,hc,ha,sub_smul]
  · obtain ⟨c,hc⟩ := hright k
    obtain ⟨a,ha⟩ := hright j
    refine ⟨0,c-a,?_⟩
    change μ ((b k).1-(b j).1) (b i).1=(c-a) • (b i).1
    rw [map_sub,LinearMap.sub_apply,hc,ha,sub_smul]
  · obtain ⟨a,ha⟩ := hmixed k k hk hk
    obtain ⟨b',hb'⟩ := hmixed k j hk hj
    obtain ⟨c,hc⟩ := hmixed j k hj hk
    obtain ⟨e,he⟩ := hmixed j j hj hj
    refine ⟨1,a-b'-c+e,?_⟩
    change μ ((b k).1-(b j).1) ((b k).1-(b j).1)=(a-b'-c+e) • d
    simp only [map_sub,LinearMap.sub_apply,ha,hb',hc,he,add_smul,sub_smul]
    abel

private theorem cube_root_exists : ∃ z : ℂ, z^2+z+1=0 := by
  let z : ℂ := (-1+Complex.I*(Real.sqrt 3 : ℝ))/2
  have h : (Real.sqrt 3 : ℂ)^2=3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  refine ⟨z,?_⟩
  dsimp [z]
  linear_combination -h/4 + (Real.sqrt 3 : ℂ)^2*Complex.I_mul_I/4

private def rootWeight (z : ℂ) (i : Fin 2) : ℂ := ![z,z^2] i
private def pc0 : Fin 3 → ℂ := ![1,0,-1]
private def pc1 : Fin 3 → ℂ := ![0,1,-1]

private theorem latin_block_coefficients (z : ℂ) (hz : z^2+z+1=0)
    (f00 f01 f10 f11 : Fin 3)
    (h1 : f00≠f01) (h2 : f00≠f10) (h3 : f01≠f11) (h4 : f10≠f11)
    (h5 : f01=f10 → f11≠f00) (a b : Fin 2) :
    ∃ k : Fin 2,
      pc1 f00-rootWeight z b*pc1 f01-rootWeight z a*pc1 f10+
        rootWeight z a*rootWeight z b*pc1 f11 =
      -(pc0 f00-rootWeight z b*pc0 f01-rootWeight z a*pc0 f10+
        rootWeight z a*rootWeight z b*pc0 f11)*rootWeight z k := by
  have hz2 : z^2= -z-1 := by linear_combination hz
  have hz3 : z^3=1 := by linear_combination (z-1)*hz
  have hz4 : z^4=z := by rw [show (4:ℕ)=3+1 by decide,pow_add,hz3,pow_one,one_mul]
  have hz5 : z^5=z^2 := by rw [show (5:ℕ)=3+2 by decide,pow_add,hz3,one_mul]
  have hz6 : z^6=1 := by rw [show (6:ℕ)=3+3 by decide,pow_add,hz3,one_mul]
  fin_cases f00 <;> fin_cases f01 <;> fin_cases f10 <;> fin_cases f11 <;>
    try (first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim |
      exact (h4 rfl).elim | exact (h5 rfl rfl).elim)
  all_goals
    fin_cases a <;> fin_cases b
  all_goals
    first
    | (refine ⟨0,?_⟩; simp [pc0,pc1,rootWeight] <;> ring_nf <;>
        simp only [hz6,hz5,hz4,hz3,hz2] <;> ring <;> simp; done)
    | (refine ⟨1,?_⟩; simp [pc0,pc1,rootWeight] <;> ring_nf <;>
        simp only [hz6,hz5,hz4,hz3,hz2] <;> ring <;> simp; done)

private theorem latin_case (μ : BilinearProduct ℂ V) (hV : finrank ℂ V=2)
    (b : Basis (Fin 3) ℂ (V × ℂ)) (hM : MB3 μ b)
    (hc : ∀ k, coef b k≠0) (ht : ∀ k,(b k).2=1) :
    HasMultiplicativeBasis μ := by
  have hprod (i j : Fin 3) : ∃ k : Fin 3, directProduct μ (scalarProduct ℂ) (b i) (b j)=b k := by
    obtain ⟨k,c,hk⟩ := hM i j
    have h1 : 1=c := by simpa [ht,smul_eq_mul] using congrArg Prod.snd hk
    exact ⟨k,by simpa [← h1] using hk⟩
  choose f hf using hprod
  let A := directProduct μ (scalarProduct ℂ)
  let e : V × ℂ := (0,1)
  have hcol (j k : Fin 3) : coef b k = ∑ i,if f i j=k then coef b i else 0 := by
    have h := congrArg ((A.flip) (b j)) (b.sum_repr e)
    dsimp only [A] at h
    simp only [map_sum,map_smul,LinearMap.flip_apply,hf] at h
    have he : A e (b j)=e := by apply Prod.ext <;> simp [A,e,ht]
    rw [he] at h
    have h' := congrArg (fun v => b.repr v k) h
    simp [map_sum,map_smul,Basis.repr_self,Finsupp.single_apply,coef,smul_eq_mul,e,mul_ite] at h'
    exact h'.symm
  have hrow (i k : Fin 3) : coef b k = ∑ j,if f i j=k then coef b j else 0 := by
    have h := congrArg (A (b i)) (b.sum_repr e)
    dsimp only [A] at h
    simp only [map_sum,map_smul,hf] at h
    have he : A (b i) e=e := by apply Prod.ext <;> simp [A,e,ht]
    rw [he] at h
    have h' := congrArg (fun v => b.repr v k) h
    simp [map_sum,map_smul,Basis.repr_self,Finsupp.single_apply,coef,smul_eq_mul,e,mul_ite] at h'
    exact h'.symm
  have col_surj (j : Fin 3) : Function.Surjective (fun i => f i j) := by
    intro k
    by_contra! he
    exact hc k (by simpa [he] using hcol j k)
  have row_surj (i : Fin 3) : Function.Surjective (f i) := by
    intro k
    by_contra! he
    exact hc k (by simpa [he] using hrow i k)
  have col_inj (j : Fin 3) : Function.Injective (fun i => f i j) :=
    Finite.injective_iff_surjective.mpr (col_surj j)
  have row_inj (i : Fin 3) : Function.Injective (f i) :=
    Finite.injective_iff_surjective.mpr (row_surj i)
  have hall (k : Fin 3) : coef b k=coef b 0 := by
    obtain ⟨j,hj⟩ := row_surj 0 k
    rw [hcol j k,Finset.sum_eq_single 0,if_pos hj]
    · intro i _ hi
      have he : f i j≠k := fun hz => hi (col_inj j (hz.trans hj.symm))
      simp [he]
    · simp
  have hsum : (b 0).1+(b 1).1+(b 2).1=0 := by
    have h := coef_sum b
    simp_rw [hall,← smul_sum] at h
    have he := (smul_eq_zero.mp h).resolve_left (hc 0)
    simpa [Fin.sum_univ_three] using he
  let p (i : Fin 3) := (b i).1
  have hP (i : Fin 3) : p i=pc0 i • p 0+pc1 i • p 1 := by
    fin_cases i <;> simp [p,pc0,pc1]
    have he : (b 2).1 = -((b 0).1+(b 1).1) := eq_neg_of_add_eq_zero_right hsum
    rw [he]; abel
  let v0 : Fin 2 → V := ![p 0,p 1]
  have hv0 : LinearIndependent ℂ v0 :=
    projection_pair_independent b (by decide : (0:Fin 3)≠1)
      (by decide : (0:Fin 3)≠2) (by decide : (1:Fin 3)≠2) (hc 2)
  let vbase := basisOfLinearIndependentOfCardEqFinrank hv0 (by simpa using hV.symm)
  have hrep (a c : ℂ) (j : Fin 2) :
      vbase.repr (a • p 0+c • p 1) j=if j=0 then a else c := by
    have h0 : p 0=vbase 0 := by simp [vbase,v0]
    have h1 : p 1=vbase 1 := by simp [vbase,v0]
    rw [h0,h1]
    fin_cases j <;> simp [Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  obtain ⟨z,hz⟩ := cube_root_exists
  have hzne : z≠z^2 := by
    intro he
    have h : z= -1/2 := by linear_combination (hz+he)/2
    rw [h] at he
    norm_num at he
  let v (a : Fin 2) := p 0-rootWeight z a • p 1
  have hvr (a : Fin 2) (c : ℂ) (j : Fin 2) :
      vbase.repr (c • v a) j=if j=0 then c else -(c*rootWeight z a) := by
    change vbase.repr (c • (p 0-rootWeight z a • p 1)) j=_
    rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,hrep]
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_fin2]
    constructor
    · intro he
      have hh := congrArg (fun x => vbase.repr x 0) (show (1:ℂ) • v 1=0 by simpa using he)
      rw [hvr] at hh
      simp at hh
    · intro c he
      have hh := congrArg (fun x => vbase.repr x 0) (he.trans (one_smul ℂ _).symm)
      repeat rw [hvr] at hh
      simp at hh
      have he' := congrArg (fun x => vbase.repr x 1) (he.trans (one_smul ℂ _).symm)
      repeat rw [hvr] at he'
      simp [hh,rootWeight] at he'
      exact hzne he'.symm
  have hp (i j : Fin 3) : μ (p i) (p j)=p (f i j) := congrArg Prod.fst (hf i j)
  have h1 : f 0 0≠f 0 1 := fun h => (by decide : (0:Fin 3)≠1) (row_inj 0 h)
  have h2 : f 0 0≠f 1 0 := fun h => (by decide : (0:Fin 3)≠1) (col_inj 0 h)
  have h3 : f 0 1≠f 1 1 := fun h => (by decide : (0:Fin 3)≠1) (col_inj 1 h)
  have h4 : f 1 0≠f 1 1 := fun h => (by decide : (0:Fin 3)≠1) (row_inj 1 h)
  have h5 : f 0 1=f 1 0 → f 1 1≠f 0 0 := by
    intro he hf'
    have a : f 0 2≠f 0 0 := fun h => (by decide : (2:Fin 3)≠0) (row_inj 0 h)
    have b' : f 0 2≠f 0 1 := fun h => (by decide : (2:Fin 3)≠1) (row_inj 0 h)
    have c : f 1 2≠f 0 0 := fun h => (by decide : (2:Fin 3)≠1) (row_inj 1 (h.trans hf'.symm))
    have d : f 1 2≠f 0 1 := fun h => (by decide : (2:Fin 3)≠0) (row_inj 1 (h.trans he))
    have hx : f 0 2=f 1 2 := by omega
    exact (by decide : (0:Fin 3)≠1) (col_inj 2 hx)
  apply pair_has μ hV v hv
  intro a c
  obtain ⟨k,hk⟩ := latin_block_coefficients z hz _ _ _ _ h1 h2 h3 h4 h5 a c
  let x := pc0 (f 0 0)-rootWeight z c*pc0 (f 0 1)-
    rootWeight z a*pc0 (f 1 0)+rootWeight z a*rootWeight z c*pc0 (f 1 1)
  let y := pc1 (f 0 0)-rootWeight z c*pc1 (f 0 1)-
    rootWeight z a*pc1 (f 1 0)+rootWeight z a*rootWeight z c*pc1 (f 1 1)
  have hx : μ (v a) (v c)=x • p 0+y • p 1 := by
    dsimp [v,x,y]
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,hp]
    rw [hP (f 0 0),hP (f 0 1),hP (f 1 0),hP (f 1 1)]
    module
  refine ⟨k,x,?_⟩
  change y = -x*rootWeight z k at hk
  rw [hx,hk]
  dsimp [v]
  rw [smul_sub,smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
/-- A one-dimensional idempotent summand cancels in dimensions zero,
one, and two over the complex numbers. -/
theorem small_dimension_cancel (μ : BilinearProduct ℂ V) (hV : finrank ℂ V≤2)
    (h : HasMultiplicativeBasis (directProduct μ (scalarProduct ℂ))) :
    HasMultiplicativeBasis μ := by
  by_cases hV1 : finrank ℂ V≤1
  · exact one_or_zero_has μ hV1
  have hV2 : finrank ℂ V=2 := by omega
  obtain ⟨I,hI,b,hb⟩ := h
  letI : Fintype I := hI
  have hcard : Fintype.card I=3 := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_prod,Module.finrank_self,hV2]
  let e := Fintype.equivFinOfCardEq hcard
  let b' := b.reindex e
  have hb' : MB3 μ b' := by
    intro i j
    obtain ⟨k,c,hk⟩ := hb (e.symm i) (e.symm j)
    exact ⟨e k,c,by simpa [b',Basis.reindex_apply] using hk⟩
  obtain ⟨B,hB,hBscalar⟩ := normalized_basis μ b' hb'
  by_cases hs : ∃ i,coef B i=0
  · obtain ⟨i,hi⟩ := hs
    exact sparse_coef_cancel μ hV2 B hB i hi
  have hc : ∀ i,coef B i≠0 := fun i h => hs ⟨i,h⟩
  by_cases hpair : ∃ i j : Fin 3,i≠j ∧ (B i).2=0 ∧ (B j).2=0
  · obtain ⟨i,j,hij,hi,hj⟩ := hpair
    exact pure_pair_cancel μ hV2 B hB i j hij hi hj hc
  by_cases hpure : ∃ i,(B i).2=0
  · obtain ⟨i,hi⟩ := hpure
    have hex : ∃ j k : Fin 3,i≠j ∧ i≠k ∧ j≠k := by
      fin_cases i
      · exact ⟨1,2,by decide,by decide,by decide⟩
      · exact ⟨0,2,by decide,by decide,by decide⟩
      · exact ⟨0,1,by decide,by decide,by decide⟩
    obtain ⟨j,k,hij,hik,hjk⟩ := hex
    have hj := (hBscalar j).resolve_left (fun hz => hpair ⟨i,j,hij,hi,hz⟩)
    have hk := (hBscalar k).resolve_left (fun hz => hpair ⟨i,k,hik,hi,hz⟩)
    exact single_pure_cancel μ hV2 B hB i j k hij hik hjk hi hj hk
  exact latin_case μ hV2 B hB hc (fun i => (hBscalar i).resolve_left (fun h => hpure ⟨i,h⟩))

end
end TruthMines.Results.MultiplicativeBasisCancellation
