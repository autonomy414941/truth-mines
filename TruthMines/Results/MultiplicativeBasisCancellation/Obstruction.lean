/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Quasigroup
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

open Module Finset
open scoped Classical

noncomputable section

private abbrev IsMB (b : Basis (Fin 3) ℂ V3) :=
  ∀ (i j : Fin 3), ∃ (k : Fin 3) (c : ℂ), op3 (b i) (b j)= c • b k

private theorem basis_line (b : Basis (Fin 3) ℂ V3) {i j : Fin 3} {c : ℂ}
    (h : b i=c • b j) : i=j := by
  by_contra hne
  have he := congrArg (fun v => b.repr v i) h
  simp [Basis.repr_self,Finsupp.single_apply,hne,Ne.symm hne,smul_eq_mul] at he

private theorem basis_coord (b : Basis (Fin 3) ℂ V3) (j : Fin 3) :
    ∃ i,b i j≠0 := by
  by_contra! h
  have he := congrArg (fun v : V3 => v j) (b.sum_repr (Pi.single j 1))
  simp [h,Finset.sum_apply,Pi.single_apply] at he

private theorem unique_remaining {i j k l : Fin 3}
    (hij : i≠j) (hki : k≠i) (hkj : k≠j) (hli : l≠i) (hlj : l≠j) : k=l := by
  omega

private theorem aa_ne : aa≠0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [aa] at he

private theorem bb_ne : bb≠0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [bb] at he

private theorem has_plane_index (b : Basis (Fin 3) ℂ V3) (hb : IsMB b) :
    ∃ j,planeVal (b j)=0 := by
  obtain ⟨i,hi⟩ := basis_coord b 2
  have hs : op3 (b i) (b i)≠0 := fun h => hi (square_zero _ |>.mp h).2
  obtain ⟨j,c,hj⟩ := hb i i
  have hc : c≠0 := fun h => hs (by simpa [h] using hj)
  have hp := congrArg planeVal hj
  rw [square_plane,planeVal_smul] at hp
  exact ⟨j,(mul_eq_zero.mp hp.symm).resolve_left hc⟩

private theorem no_nil_basis (b : Basis (Fin 3) ℂ V3) (hb : IsMB b)
    (h : Fin 3) (hH : planeVal (b h)=0) (i : Fin 3) :
    op3 (b i) (b i)≠0 := by
  intro hi
  obtain ⟨hprod,h2⟩ := (square_zero _).mp hi
  have hn : b i≠0 := b.ne_zero i
  have hj : ∃ j,(b i 0*b j 1≠0 ∧ b i 1=0) ∨
      (b i 1*b j 0≠0 ∧ b i 0=0) := by
    rcases mul_eq_zero.mp hprod with h0 | h1
    · have h1 : b i 1≠0 := by
        intro hz
        apply hn
        funext t; fin_cases t <;> simp [h0,hz,h2]
      obtain ⟨j,hj⟩ := basis_coord b 0
      exact ⟨j,Or.inr ⟨mul_ne_zero h1 hj,h0⟩⟩
    · have h0 : b i 0≠0 := by
        intro hz
        apply hn
        funext t; fin_cases t <;> simp [h1,hz,h2]
      obtain ⟨j,hj⟩ := basis_coord b 1
      exact ⟨j,Or.inl ⟨mul_ne_zero h0 hj,h1⟩⟩
  obtain ⟨j,hj⟩ := hj
  let a := b i 0*b j 1
  let c := b i 1*b j 0
  have hcases : (a≠0 ∧ c=0) ∨ (c≠0 ∧ a=0) := by
    rcases hj with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · exact Or.inl ⟨hn,by simp [c,hz]⟩
    · exact Or.inr ⟨hn,by simp [a,hz]⟩
  have hplane_i : planeVal (b i)≠0 := by
    rcases hj with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · simpa [planeVal,hz,h2] using (show b i 0 ≠ 0 from fun hz => hn (by simp [hz]))
    · simpa [planeVal,hz,h2] using (show b i 1 ≠ 0 from fun hz => hn (by simp [hz]))
  have hih : i≠h := fun he => hplane_i (by simpa [he] using hH)
  obtain ⟨k,ak,hk⟩ := hb i j
  obtain ⟨l,al,hl⟩ := hb j i
  have hpk : planeVal (op3 (b i) (b j))≠0 := by
    rw [planeVal_prod]
    change Complex.I*(a-c)≠0
    rcases hcases with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · simp [hz,hn,Complex.I_ne_zero]
    · simp [hz,hn,Complex.I_ne_zero]
  have hpl : planeVal (op3 (b j) (b i))≠0 := by
    rw [planeVal_prod,mul_comm (b j 0),mul_comm (b j 1)]
    change Complex.I*(c-a)≠0
    rcases hcases with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · simp [hz,hn,Complex.I_ne_zero]
    · simp [hz,hn,Complex.I_ne_zero]
  have hkh : k≠h := by
    intro he; subst k
    exact hpk (by rw [hk,planeVal_smul,hH,mul_zero])
  have hlh : l≠h := by
    intro he; subst l
    exact hpl (by rw [hl,planeVal_smul,hH,mul_zero])
  have hki : k≠i := by
    intro he; subst k
    have hh := congrFun hk 2
    have hm : bb*a+aa*c=0 := by
      simpa [op3_apply,mix,vec,a,c,h2,smul_eq_mul] using hh
    rcases hcases with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · exact mul_ne_zero bb_ne hn (by simpa [hz] using hm)
    · exact mul_ne_zero aa_ne hn (by simpa [hz] using hm)
  have hli : l≠i := by
    intro he; subst l
    have hh := congrFun hl 2
    have hm : bb*c+aa*a=0 := by
      simpa [op3_apply,mix,vec,a,c,h2,smul_eq_mul,mul_comm (b j 0),mul_comm (b j 1)] using hh
    rcases hcases with ⟨hn,hz⟩ | ⟨hn,hz⟩
    · exact mul_ne_zero aa_ne hn (by simpa [hz] using hm)
    · exact mul_ne_zero bb_ne hn (by simpa [hz] using hm)
  have he := unique_remaining hih hki hkh hli hlh
  have hak : ak≠0 := fun hz => hpk (by rw [hk,planeVal_smul,hz,zero_mul])
  have hal : al≠0 := fun hz => hpl (by rw [hl,planeVal_smul,hz,zero_mul])
  have hline : al • op3 (b i) (b j)=ak • op3 (b j) (b i) := by
    rw [hk,hl,he,smul_smul,smul_smul,mul_comm al]
  have hvec : al • vec a c 0=ak • vec c a 0 := by
    apply mix_injective
    rw [mix_smul,mix_smul]
    simpa [op3_apply,a,c,h2,mul_comm (b j 0),mul_comm (b j 1)] using hline
  rcases hcases with ⟨hn,hz⟩ | ⟨hn,hz⟩
  · have ht := congrFun hvec 0
    exact mul_ne_zero hal hn (by simpa [vec,hz,smul_eq_mul] using ht)
  · have ht := congrFun hvec 1
    exact mul_ne_zero hal hn (by simpa [vec,hz,smul_eq_mul] using ht)

/-- Two independent vectors in the square plane have nonzero alternating
first-two-coordinate determinant. -/
private theorem plane_cross (b : Basis (Fin 3) ℂ V3) {i j : Fin 3}
    (hij : i≠j) (hi : planeVal (b i)=0) (hj : planeVal (b j)=0) :
    b i 0*b j 1-b i 1*b j 0≠0 := by
  intro hcross
  have hx : b i 0≠0 ∨ b i 1≠0 := by
    by_contra! h
    apply b.ne_zero i
    funext k; fin_cases k
    · exact h.1
    · exact h.2
    · change b i 2=0
      unfold planeVal at hi
      linear_combination -(hi)/2 + h.1/2 + h.2/2
  rcases hx with h0 | h1
  · let a := b j 0 / b i 0
    have he : b j=a • b i := by
      have ha : a*b i 0=b j 0 := div_mul_cancel₀ _ h0
      have hb : a*b i 1=b j 1 := by
        dsimp [a]
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff h0).2
        simpa [mul_comm] using (sub_eq_zero.mp hcross).symm
      funext k; fin_cases k
      · exact ha.symm
      · exact hb.symm
      · change b j 2=a*b i 2
        unfold planeVal at hi hj
        linear_combination -(hj)/2 + a*hi/2 - ha/2 - hb/2
    exact hij (basis_line b he).symm
  · let a := b j 1 / b i 1
    have he : b j=a • b i := by
      have hb : a*b i 1=b j 1 := div_mul_cancel₀ _ h1
      have ha : a*b i 0=b j 0 := by
        dsimp [a]
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff h1).2
        simpa [mul_comm] using sub_eq_zero.mp hcross
      funext k; fin_cases k
      · exact ha.symm
      · exact hb.symm
      · change b j 2=a*b i 2
        unfold planeVal at hi hj
        linear_combination -(hj)/2 + a*hi/2 - ha/2 - hb/2
    exact hij (basis_line b he).symm

private theorem two_plane_impossible (b : Basis (Fin 3) ℂ V3) (hb : IsMB b)
    {i j : Fin 3} (hij : i≠j) (hi : planeVal (b i)=0) (hj : planeVal (b j)=0) : False := by
  have hp : planeVal (op3 (b i) (b j))≠0 := by
    rw [planeVal_prod]
    exact mul_ne_zero Complex.I_ne_zero (plane_cross b hij hi hj)
  have hq : planeVal (op3 (b j) (b i))≠0 := by
    rw [planeVal_prod]
    exact mul_ne_zero Complex.I_ne_zero (plane_cross b hij.symm hj hi)
  obtain ⟨k,a,hk⟩ := hb i j
  obtain ⟨l,c,hl⟩ := hb j i
  have hki : k≠i := fun h => hp (by rw [hk,h,planeVal_smul,hi,mul_zero])
  have hkj : k≠j := fun h => hp (by rw [hk,h,planeVal_smul,hj,mul_zero])
  have hli : l≠i := fun h => hq (by rw [hl,h,planeVal_smul,hi,mul_zero])
  have hlj : l≠j := fun h => hq (by rw [hl,h,planeVal_smul,hj,mul_zero])
  have hkl := unique_remaining hij hki hkj hli hlj
  have hkH : planeVal (b k)≠0 := fun h => hp (by rw [hk,planeVal_smul,h,mul_zero])
  have hneg : c=-a := by
    have he : planeVal (op3 (b j) (b i)) = -planeVal (op3 (b i) (b j)) := by
      rw [planeVal_prod,planeVal_prod]; ring
    rw [hl,hk,← hkl,planeVal_smul,planeVal_smul,← neg_mul] at he
    exact mul_right_cancel₀ hkH he
  have hsum : op3 (b i) (b j)+op3 (b j) (b i)=0 := by
    rw [hk,hl,← hkl,hneg,neg_smul,add_neg_cancel]
  have hxy : b i 0*b j 1 + b j 0*b i 1=0 ∧ b i 2*b j 2=0 := by
    rw [op3_apply,op3_apply,← mix_add,← mix_zero] at hsum
    have he := mix_injective hsum
    have h0 := congrFun he 0
    have h2 := congrFun he 2
    simp [vec] at h0 h2
    constructor
    · exact h0
    · linear_combination h2/2
  have impossible_of_zero {u v : Fin 3} (huv : u≠v)
      (hu : planeVal (b u)=0) (hv : planeVal (b v)=0)
      (hu2 : b u 2=0) (hcross : b u 0*b v 1+b v 0*b u 1=0) : False := by
    have hu1 : b u 1= - b u 0 := by
      unfold planeVal at hu
      rw [hu2,mul_zero,sub_zero] at hu
      linear_combination hu
    have hu0 : b u 0≠0 := by
      intro hz
      apply b.ne_zero u
      funext t; fin_cases t <;> simp [hz,hu2,hu1]
    have hveq : b v 1=b v 0 := by
      apply mul_left_cancel₀ hu0
      rw [hu1] at hcross
      linear_combination hcross
    have hveq' : b v 2=b v 0 := by
      unfold planeVal at hv
      rw [hveq] at hv
      linear_combination -hv/2
    have hv0 : b v 0≠0 := by
      intro hz
      apply b.ne_zero v
      funext t; fin_cases t <;> simp [hz,hveq,hveq']
    obtain ⟨t,g,ht⟩ := hb v v
    have hs2 : op3 (b v) (b v) 2 ≠0 := by
      simp [op3_apply,mix,vec,hveq,hveq',aa,bb]
      intro hz
      apply mul_ne_zero hv0 hv0
      linear_combination 2*hz
    have htH : planeVal (b t)=0 := by
      have hg : g≠0 := by
        intro hz
        exact hs2 (by simpa [hz] using congrFun ht 2)
      have he := congrArg planeVal ht
      rw [square_plane,planeVal_smul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hg
    have htk : t≠k := fun hh => hkH (by simpa [hh] using htH)
    have htu : t≠u := by
      intro hh; subst t
      exact hs2 (by simpa [hu2,smul_eq_mul] using congrFun ht 2)
    have htv : t≠v := by
      intro hh; subst t
      have ht0 := congrFun ht 0
      have ht1 := congrFun ht 1
      simp [op3_apply,mix,vec,hveq,hveq',smul_eq_mul,aa,bb] at ht0 ht1
      have hzero : Complex.I*(b v 0*b v 0)=0 := by
        linear_combination (ht1-ht0)/2
      exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hv0 hv0) hzero
    have htk' : u=k ∨ v=k ∨ t=k := by omega
    rcases htk' with hh | hh | hh
    · exact hkH (by simpa [hh] using hu)
    · exact hkH (by simpa [hh] using hv)
    · exact htk hh
  rcases mul_eq_zero.mp hxy.2 with hz | hz
  · exact impossible_of_zero hij hi hj hz hxy.1
  · exact impossible_of_zero hij.symm hj hi hz (by simpa [add_comm] using hxy.1)

private theorem scalar_right_smul (x y : V3) (c : ℂ) :
    op3 x (c • y)=c • op3 x y := map_smul _ _ _

private theorem scalar_left_smul (x y : V3) (c : ℂ) :
    op3 (c • x) y=c • op3 x y := by
  rw [map_smul]; rfl

private theorem normalized_square (w : V3) (z μ : ℂ)
    (hw : w=vec (1-Complex.I*z) (1+Complex.I*z) 1)
    (hs : op3 w w=μ • w) :
    (1-Complex.I*z)*(1+Complex.I*z)=2*μ ∧ μ*z=1 := by
  rw [hw] at hs
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  have h2 := congrFun hs 2
  simp [op3_apply,mix,vec,aa,bb,smul_eq_mul] at h0 h1 h2
  constructor
  · linear_combination 2*h2
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (h0-h1)/2

private theorem unique_plane_impossible (b : Basis (Fin 3) ℂ V3) (hb : IsMB b)
    (h : Fin 3) (hH : planeVal (b h)=0)
    (hu : ∀ i, planeVal (b i)=0 → i=h) : False := by
  have hs (i : Fin 3) : ∃ c : ℂ, c≠0 ∧ op3 (b i) (b i)=c • b h := by
    obtain ⟨k,c,hk⟩ := hb i i
    have hc : c≠0 := fun hz => no_nil_basis b hb h hH i (by simpa [hz] using hk)
    have he := congrArg planeVal hk
    rw [square_plane,planeVal_smul] at he
    exact ⟨c,hc,by rwa [hu k ((mul_eq_zero.mp he.symm).resolve_left hc)] at hk⟩
  obtain ⟨k,hk,hhs⟩ := hs h
  have ht : b h 2≠0 := by
    intro hz
    have hp : b h 1= - b h 0 := by
      unfold planeVal at hH
      rw [hz,mul_zero,sub_zero] at hH
      linear_combination hH
    have h0 : b h 0≠0 := by
      intro he
      apply b.ne_zero h
      funext t; fin_cases t <;> simp [he,hp,hz]
    have h2 := congrFun hhs 2
    simp [op3_apply,mix,vec,aa,bb,smul_eq_mul,hz,hp] at h2
    apply mul_ne_zero h0 h0
    linear_combination -2*h2
  let w : V3 := (b h 2)⁻¹ • b h
  let z : ℂ := Complex.I*(w 0-w 1)/2
  let μ : ℂ := (b h 2)⁻¹*k
  have hw2 : w 2=1 := inv_mul_cancel₀ ht
  have hwH : planeVal w=0 := by rw [show w=(b h 2)⁻¹ • b h from rfl,planeVal_smul,hH,mul_zero]
  have hi : Complex.I*Complex.I=-1 := Complex.I_mul_I
  have hw : w=vec (1-Complex.I*z) (1+Complex.I*z) 1 := by
    have hsum : w 0+w 1=2 := by
      unfold planeVal at hwH
      rw [hw2,mul_one,sub_eq_zero] at hwH
      exact hwH
    funext j
    fin_cases j
    · change w 0=1-Complex.I*z
      dsimp [z]
      linear_combination hsum/2 + (w 0-w 1)*hi/2
    · change w 1=1+Complex.I*z
      dsimp [z]
      linear_combination hsum/2 - (w 0-w 1)*hi/2
    · exact hw2
  have hws : op3 w w=μ • w := by
    dsimp only [w,μ]
    rw [scalar_left_smul,scalar_right_smul,hhs,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  obtain ⟨hab,hμz⟩ := normalized_square w z μ hw hws
  have hzn : z≠0 := fun hz => by simp [hz] at hμz
  have hμn : μ≠0 := fun hz => by simp [hz] at hμz
  have hpoly : z^3+z-2=0 := by
    linear_combination z*hab + z^3*hi + 2*hμz
  have hw0 : w 0≠0 := by
    rw [hw]
    change 1-Complex.I*z≠0
    intro hz
    rw [hz,zero_mul] at hab
    exact mul_ne_zero (by norm_num : (2:ℂ)≠0) hμn hab.symm
  have hw1 : w 1≠0 := by
    rw [hw]
    change 1+Complex.I*z≠0
    intro hz
    rw [hz,mul_zero] at hab
    exact mul_ne_zero (by norm_num : (2:ℂ)≠0) hμn hab.symm
  let R : V3 →ₗ[ℂ] V3 := op3.flip w
  have hRi : Function.Injective R := by
    intro x y he
    change op3 x w=op3 y w at he
    have he' := mix_injective he
    funext j
    fin_cases j
    · exact mul_right_cancel₀ hw1 (congrFun he' 0)
    · exact mul_right_cancel₀ hw0 (congrFun he' 1)
    · exact mul_right_cancel₀ (by simpa [hw2]) (congrFun he' 2)
  have hR (i : Fin 3) : ∃ (j : Fin 3) (c : ℂ), c≠0 ∧ R (b i)=c • b j := by
    obtain ⟨j,c,hj⟩ := hb i h
    have he : R (b i)=((b h 2)⁻¹*c) • b j := by
      change op3 (b i) ((b h 2)⁻¹ • b h)=_
      rw [scalar_right_smul,hj,smul_smul]
    refine ⟨j,(b h 2)⁻¹*c,?_,he⟩
    intro hz
    apply b.ne_zero i
    apply hRi
    rw [he,hz,zero_smul,map_zero]
  choose σ lam hlam hRlam using hR
  have hσ : Function.Injective σ := by
    intro i j he
    apply basis_line b (c := lam i/(lam j))
    apply hRi
    rw [hRlam,map_smul,hRlam,he,smul_smul,div_mul_cancel₀ _ (hlam j)]
  have hhR : R (b h)=μ • b h := by
    change op3 (b h) ((b h 2)⁻¹ • b h)=_
    rw [scalar_right_smul,hhs,smul_smul]
  have hhσ : σ h=h := by
    apply basis_line b (c := (lam h)⁻¹*μ)
    calc
      b (σ h) = (lam h)⁻¹ • (lam h • b (σ h)) := by
        rw [smul_smul,inv_mul_cancel₀ (hlam h),one_smul]
      _ = _ := by rw [← hRlam,hhR,smul_smul]
  have hhlam : lam h=μ := by
    have he := (hRlam h).symm.trans hhR
    rw [hhσ] at he
    apply mul_right_cancel₀ ht
    exact congrFun he 2
  have htrace : LinearMap.trace ℂ V3 R=(1-z)/2 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)) R,Matrix.trace,
      Fin.sum_univ_three]
    simp [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,R,
      op3_apply,hw,mix,vec,aa,bb,Pi.single_apply]
    linear_combination z*hi/2
  have hfix : ∀ i, σ i=i := by
    intro i
    by_contra hni
    have hih : i≠h := fun he => hni (by simpa [he] using hhσ)
    have hσh : σ i≠h := fun he => hih (hσ (he.trans hhσ.symm))
    have hother : ∀ j, j≠h → σ j≠j := by
      intro j hj he
      have hji : j≠i := fun hji => hni (by simpa [hji] using he)
      have hσj : σ i≠j := fun hz => hji.symm (hσ (hz.trans he.symm))
      exact hσj (unique_remaining hih hni hσh hji hj)
    have hr (j : Fin 3) : b.repr (R (b j)) j=if j=h then μ else 0 := by
      by_cases hj : j=h
      · subst j
        rw [hhR]
        simp [Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
      · rw [hRlam]
        simp [Basis.repr_self,Finsupp.single_apply,smul_eq_mul,hj,hother j hj,
          Ne.symm (hother j hj)]
    have he : LinearMap.trace ℂ V3 R=μ := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b R,Matrix.trace]
      simp_rw [Matrix.diag_apply,LinearMap.toMatrix_apply,hr]
      simp
    have htr : (1-z)/2=μ := htrace.symm.trans he
    have hz2 : z^2-z+2=0 := by linear_combination -2*z*htr-2*hμz
    have bad : (-4:ℂ)=0 := by linear_combination hpoly-(z+1)*hz2
    norm_num at bad
  have coord_relation (i : Fin 3) (hi' : i≠h) :
      ∃ x : ℂ, x≠0 ∧ x≠1 ∧
        (b i 2)⁻¹ • b i=vec ((1-Complex.I*z)*x) ((1+Complex.I*z)*x⁻¹) 1 ∧
        (-Complex.I*(2+z)-z-z^2)*x=z^2 := by
    obtain ⟨a,ha,has⟩ := hs i
    have hf : b i 2≠0 := by
      intro hz
      have h0 := congrFun has 0
      have h1 := congrFun has 1
      simp [op3_apply,mix,vec,aa,bb,smul_eq_mul,hz] at h0 h1
      have hzero : a*(b h 0-b h 1)=0 := by linear_combination h1-h0
      have hw01 : w 0-w 1≠0 := by
        rw [hw]
        change (1-Complex.I*z)-(1+Complex.I*z)≠0
        intro hh
        apply mul_ne_zero Complex.I_ne_zero hzn
        linear_combination -hh/2
      apply hw01
      change (b h 2)⁻¹*b h 0-(b h 2)⁻¹*b h 1=0
      rw [← mul_sub,(mul_eq_zero.mp hzero).resolve_left ha,mul_zero]
    let v : V3 := (b i 2)⁻¹ • b i
    have hv2 : v 2=1 := inv_mul_cancel₀ hf
    let t : ℂ := ((b i 2)⁻¹)^2*a*(b h 2)
    have hvs : op3 v v=t • w := by
      dsimp only [v,t,w]
      rw [scalar_left_smul,scalar_right_smul,has,smul_smul,smul_smul,smul_smul]
      congr 1
      rw [mul_assoc (((b i 2)⁻¹)^2*a),mul_inv_cancel₀ ht,mul_one]
      ring
    have hvprod : v 0*v 1=2*μ := by
      have hv0 := congrFun hvs 0
      have hv1 := congrFun hvs 1
      have hvlast := congrFun hvs 2
      simp [op3_apply,mix,vec,aa,bb,smul_eq_mul,hw,hv2] at hv0 hv1 hvlast
      have htμ : t=μ := by
        apply mul_right_cancel₀ hzn
        apply mul_left_cancel₀ Complex.I_ne_zero
        linear_combination (hv0-hv1)/2 - Complex.I*hμz
      linear_combination 2*hvlast+2*htμ
    have hv0n : v 0≠0 := fun hz => by
      rw [hz,zero_mul] at hvprod
      exact mul_ne_zero (by norm_num : (2:ℂ)≠0) hμn hvprod.symm
    let x : ℂ := v 0/(1-Complex.I*z)
    have hAn : 1-Complex.I*z≠0 := by simpa [hw,vec] using hw0
    have hBn : 1+Complex.I*z≠0 := by simpa [hw,vec] using hw1
    have hxn : x≠0 := div_ne_zero hv0n hAn
    have h0 : v 0=(1-Complex.I*z)*x := by
      dsimp [x]
      rw [mul_comm (1-Complex.I*z),div_mul_cancel₀ _ hAn]
    have h1 : v 1=(1+Complex.I*z)*x⁻¹ := by
      apply mul_left_cancel₀ hv0n
      rw [hvprod,h0]
      symm
      calc
        (1-Complex.I*z)*x*((1+Complex.I*z)*x⁻¹)
            = (1-Complex.I*z)*(1+Complex.I*z)*(x*x⁻¹) := by ring
        _ = 2*μ := by rw [mul_inv_cancel₀ hxn,mul_one,hab]
    have hve : v=vec ((1-Complex.I*z)*x) ((1+Complex.I*z)*x⁻¹) 1 := by
      funext j; fin_cases j
      · exact h0
      · exact h1
      · exact hv2
    have hx1 : x≠1 := by
      intro hz
      have he : v=w := by simpa [hz,hw] using hve
      have he' : b i=(b i 2*(b h 2)⁻¹) • b h := by
        calc
          b i=b i 2 • v := by
            dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hf,one_smul]
          _ = _ := by rw [he,show w=(b h 2)⁻¹ • b h from rfl,smul_smul]
      exact hi' (basis_line b he')
    have hvr : op3 v w=lam i • v := by
      change R ((b i 2)⁻¹ • b i)=lam i • ((b i 2)⁻¹ • b i)
      rw [map_smul,hRlam,hfix,smul_smul,smul_smul,mul_comm ((b i 2)⁻¹)]
    have hright0 := congrFun hvr 0
    have hright1 := congrFun hvr 1
    have hright2 := congrFun hvr 2
    rw [hve,hw] at hright0 hright1 hright2
    simp [op3_apply,mix,vec,aa,bb,smul_eq_mul] at hright0 hright1 hright2
    let y : ℂ := x⁻¹
    have hxy : x*y=1 := mul_inv_cancel₀ hxn
    -- First simplify the three eigenvector equations using AB=2μ.
    have hr0 : μ*((1+Complex.I)*x+(1-Complex.I)*y)/2-Complex.I =
        lam i*(1-Complex.I*z)*x := by
      dsimp [y]
      linear_combination hright0 - (((1+Complex.I)*x+(1-Complex.I)*x⁻¹)/4)*hab
    have hr1 : μ*((1+Complex.I)*x+(1-Complex.I)*y)/2+Complex.I =
        lam i*(1+Complex.I*z)*y := by
      dsimp [y]
      linear_combination hright1 - (((1+Complex.I)*x+(1-Complex.I)*x⁻¹)/4)*hab
    have hr2 : μ*((1-Complex.I)*x+(1+Complex.I)*y)/2=lam i := by
      dsimp [y]
      linear_combination hright2 - (((1-Complex.I)*x+(1+Complex.I)*x⁻¹)/4)*hab
    have e1 : (1-Complex.I*z)*x^2+(1-Complex.I*(1+z))*x+1=0 := by
      have H : (1-Complex.I)*(x-1)*((1-Complex.I*z)*x^2+
          (1-Complex.I*(1+z))*x+1)=0 := by
        linear_combination -2*z*x*hr0+2*z*(1-Complex.I*z)*x^2*hr2
          - ((1-Complex.I*z)*((1-Complex.I)*x^3+(1+Complex.I)*x^2*y)-
              (1+Complex.I)*x^2-(1-Complex.I)*x*y)*hμz
          - ((1-Complex.I*z)*(1+Complex.I)*x-(1-Complex.I))*hxy
          + (x^2-x)*hi
      have hn : (1-Complex.I:ℂ)≠0 := by
        intro hh
        have he := congrArg Complex.re hh
        norm_num at he
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hn (sub_ne_zero.mpr hx1))
    have e2 : x^2+(1+Complex.I*(1+z))*x+(1+Complex.I*z)=0 := by
      have H : (-(1+Complex.I))*(x-1)*(x^2+
          (1+Complex.I*(1+z))*x+(1+Complex.I*z))=0 := by
        linear_combination -2*z*x^2*hr1+2*z*(1+Complex.I*z)*x^2*y*hr2
          - ((1+Complex.I*z)*((1-Complex.I)*x^3*y+(1+Complex.I)*x^2*y^2)-
              (1+Complex.I)*x^3-(1-Complex.I)*x^2*y)*hμz
          - ((1+Complex.I*z)*((1-Complex.I)*x^2+(1+Complex.I)*(x*y+1))-
              (1-Complex.I)*x)*hxy + (-x^2+x)*hi
      have hn : (-(1+Complex.I):ℂ)≠0 := by
        intro hh
        have he := congrArg Complex.re hh
        norm_num at he
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hn (sub_ne_zero.mpr hx1))
    refine ⟨x,hxn,hx1,hve,?_⟩
    linear_combination e1-(1-Complex.I*z)*e2-((z+z^2)*x+z^2)*hi
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ (i j : Fin 3), i≠h ∧ j≠h ∧ i≠j := by
    fin_cases h
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨x,hxn,hx1,hvx,hCx⟩ := coord_relation i hi
  obtain ⟨y,hyn,hy1,hvy,hCy⟩ := coord_relation j hj
  have hC : -Complex.I*(2+z)-z-z^2≠0 := by
    intro hz
    rw [hz,zero_mul] at hCx
    exact (pow_ne_zero 2 hzn) hCx.symm
  have hxy : x=y := mul_left_cancel₀ hC (hCx.trans hCy.symm)
  have hvi : (b i 2)⁻¹ • b i=(b j 2)⁻¹ • b j := by rw [hvx,hvy,hxy]
  have hbi : b i 2≠0 := by
    intro hz
    simp [hz] at hvx
    have he := congrFun hvx 2
    simp [vec] at he
  have he : b i=(b i 2*(b j 2)⁻¹) • b j := by
    calc
      b i=b i 2 • ((b i 2)⁻¹ • b i) := by rw [smul_smul,mul_inv_cancel₀ hbi,one_smul]
      _ = _ := by rw [hvi,smul_smul]
  exact hij (basis_line b he)

theorem op3_noMB : ¬HasMultiplicativeBasis op3 := by
  rintro ⟨I,hI,b,hb⟩
  letI : Fintype I := hI
  have hc : Fintype.card I=3 := by
    rw [← Module.finrank_eq_card_basis b]
    simp [V3]
  let e := Fintype.equivFinOfCardEq hc
  let b' := b.reindex e
  have hb' : IsMB b' := by
    intro i j
    obtain ⟨k,c,hk⟩ := hb (e.symm i) (e.symm j)
    exact ⟨e k,c,by simpa [b',Basis.reindex_apply] using hk⟩
  obtain ⟨h,hH⟩ := has_plane_index b' hb'
  have hu : ∀ i,planeVal (b' i)=0 → i=h := by
    intro i hi
    by_contra hne
    exact two_plane_impossible b' hb' hne hi hH
  exact unique_plane_impossible b' hb' h hH hu

end
end TruthMines.Results.MultiplicativeBasisCancellation
