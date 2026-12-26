/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Upper
public import TruthMines.Results.SliceProduct.Statement
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Matching-order lower bound from the genuine scalar field
multiplication tensor. Ground-field nondegeneracy gives full ordinary
slice rank; recentered q-th roots give the low-degree codimension
over the algebraic closure. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Lower

open Finset Module Core.Algebra.SliceRank TensorProduct Algebra.TensorProduct Filter Topology
open Core.Algebra.TensorStrength (assemble layer layer_mul layer_zero past_top word)
open PureBasis PureRoots Digits Volume TailCoupling
open scoped TensorProduct Classical

noncomputable section

variable {K L E I : Type} [Field K] [Field L] [Field E] [Algebra K L]
  [Algebra K E] [Fintype I] {d : ℕ} [NeZero d]

abbrev mult (D : L→ₗ[K]K) (b : Basis I K L) : (Fin d→ I)→ K :=
  TruthMines.Results.SliceProduct.mult (Fin d) D b

theorem eval_mult (D : L→ₗ[K]K) (b : Basis I K L) (x : Fin d→ I→ K) :
    form (mult D b) x = D (∏ i,b.equivFun.symm (x i)) := by
  simp only [Basis.equivFun_symm_apply,Fintype.prod_sum,map_sum,form,
    TruthMines.Results.SliceProduct.mult]
  refine sum_congr rfl fun f _ => ?_
  have hp : ∏ i,x i (f i) • b (f i) = (∏ i,x i (f i)) • ∏ i,b (f i) := by
    simp [Algebra.smul_def,prod_mul_distrib]
  rw [hp,map_smul,smul_eq_mul,mul_comm]

private def fieldPair (D : L→ₗ[K]K) (c : L) : L→ₗ[K]Module.Dual K L where
  toFun v :=
    { toFun := fun u => D (c*v*u)
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by
        intro a x
        simp only [Algebra.smul_def,smul_eq_mul]
        rw [show c * v * (algebraMap K L a*x) = algebraMap K L a*(c*v*x) by ring,
          ← Algebra.smul_def,map_smul,smul_eq_mul]
        simp }
  map_add' v w := by ext u; simp [mul_add,add_mul]
  map_smul' a v := by
    ext u
    change D (c*(a • v)*u) = a • D (c*v*u)
    rw [show c*(a • v)*u=a • (c*v*u) by simp [Algebra.smul_def]; ring,map_smul]

private theorem fieldPair_injective (D : L→ₗ[K]K) (hD : D 1=1) {c : L} (hc : c≠0) :
    Function.Injective (fieldPair D c) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hn
  have hv' : fieldPair D c v = 0 := LinearMap.mem_ker.mp hv
  have h := congrArg (fun f : Module.Dual K L => f ((c*v)⁻¹)) hv'
  change D (c*v*(c*v)⁻¹)=0 at h
  rw [mul_inv_cancel₀ (mul_ne_zero hc hn),hD] at h
  exact one_ne_zero h

/-- The multiplication tensor of a finite actual field extension has
its full ground-field slice rank lower bound. Only nondegeneracy of
the final two slots is needed. -/
theorem ground_full (hd : 2≤ d) (D : L→ₗ[K]K) (hD : D 1=1) (b : Basis I K L) :
    Fintype.card I≤ sliceRank (mult (d:=d) D b) := by
  classical
  letI : FiniteDimensional K L := b.finiteDimensional_of_finite
  have hdim : finrank K L=Fintype.card I := finrank_eq_card_basis b
  by_contra! hno
  obtain ⟨U,hU,hcost⟩ := Core.Algebra.SliceRank.optimal (mult (d:=d) D b)
  have hcost' : cost U<Fintype.card I := hcost.trans_lt hno
  let V (i : Fin d) : Submodule K L := (U i).map b.equivFun.symm.toLinearMap
  have hVdim (i : Fin d) : finrank K (V i)=finrank K (U i) :=
    LinearEquiv.finrank_map_eq _ _
  have hV (i : Fin d) : V i≠⊥ := by
    intro h
    have he := hVdim i
    rw [h,finrank_bot] at he
    have hle := single_le_sum (f := fun i => Fintype.card I-finrank K (U i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    change Fintype.card I-finrank K (U i)≤ cost U at hle
    omega
  choose w hw hw0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hV i)
  let j : Fin d := ⟨0,by omega⟩
  let k : Fin d := ⟨1,by omega⟩
  have hjk : j≠k := by simp [j,k]
  let c := ∏ i∈(univ.erase j).erase k,w i
  have hc : c≠0 := prod_ne_zero_iff.mpr fun i _ => hw0 i
  have hLift (i : Fin d) {v : L} (hv : v∈V i) : b.equivFun v∈U i := by
    obtain ⟨y,hy,rfl⟩ := hv
    change b.equivFun (b.equivFun.symm y)∈U i
    rwa [LinearEquiv.apply_symm_apply]
  have hzero (u v : L) (hu : u∈V j) (hv : v∈V k) : D (c*v*u)=0 := by
    let y (i : Fin d) := if i=j then u else if i=k then v else w i
    have hy (i : Fin d) : y i∈V i := by
      by_cases hij : i=j
      · subst i
        simp [y,hu]
      by_cases hik : i=k
      · subst i
        simp [y,Ne.symm hjk,hv]
      simp [y,hij,hik,hw]
    let x (i : Fin d) := b.equivFun (y i)
    have hz := hU x (fun i => hLift i (hy i))
    rw [eval_mult] at hz
    have he (i : Fin d) : b.equivFun.symm (x i)=y i := by simp [x]
    simp only [he] at hz
    have hprod : (∏ i,y i)=c*v*u := by
      rw [← prod_erase_mul univ y (mem_univ j),← prod_erase_mul (univ.erase j) y
        (mem_erase.mpr ⟨Ne.symm hjk,mem_univ k⟩)]
      have hother : (∏ i∈(univ.erase j).erase k,y i)=c := by
        apply prod_congr rfl
        intro i hi
        simp [y,(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]
      simp [hother,y,Ne.symm hjk]
    rwa [hprod] at hz
  let f := (fieldPair D c).comp (V k).subtype
  have hf : Function.Injective f :=
    (fieldPair_injective D hD hc).comp Subtype.val_injective
  have hr : LinearMap.range f≤(V j).dualAnnihilator := by
    rintro _ ⟨v,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun u hu => hzero u v hu v.prop
  have hrank := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hf] at hrank
  have hAnn := Subspace.finrank_add_finrank_dualAnnihilator_eq (V j)
  rw [hdim,hVdim j] at hAnn
  rw [hVdim k] at hrank
  have hsum : (Fintype.card I-finrank K (U j))+
      (Fintype.card I-finrank K (U k))≤ cost U := by
    have he := sum_le_sum_of_subset (f := fun i : Fin d => Fintype.card I-finrank K (U i))
      (subset_univ ({j,k}:Finset (Fin d)))
    simpa [hjk,cost] using he
  have hjle := (U j).finrank_le
  have hkle := (U k).finrank_le
  rw [finrank_pi] at hjle hkle
  omega

theorem rank_pos_of_eval {F : Type} [Field F] (T : (Fin d→ I)→ F)
    (x : Fin d→ I→ F) (hx : form T x≠0) : 0<sliceRank T := by
  by_contra! h
  obtain ⟨U,hU,hc⟩ := Core.Algebra.SliceRank.optimal T
  have he (i : Fin d) : U i=⊤ := by
    have hd := single_le_sum (f := fun i => Fintype.card I-finrank F (U i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    change Fintype.card I-finrank F (U i)≤ cost U at hd
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_pi]
    exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hd.trans (hc.trans h)))
  exact hx (hU x (fun i => by rw [he i]; trivial))

section High

variable {A : Type} [CommRing A] [Algebra E A] {r q : ℕ}

/-- High total-degree layers kill every product of d members. The
quotient is spanned by the genuine bounded low-tail monomials. -/
theorem high_space (hd : 0<d) (hq : 0<q) (s : Fin r→ A) (hs : ∀ i,s i^q=0)
    (f : (I→ E)→ₗ[E]A) (hf : ∀ x,f x∈Algebra.adjoin E (Set.range s)) :
    ∃ U : Submodule E (I→ E), Leading.codim U≤ Fintype.card (Low d r (q-1)) ∧
      ∀ x : Fin d→ I→ E, (∀ i,x i∈U) → ∏ i,f (x i)=0 := by
  classical
  let t := r*(q-1)/d+1
  let H := layer E s t
  let g := H.mkQ.comp f
  let b : Low d r (q-1)→ A ⧸ H := fun a => H.mkQ (word s fun i => (a.val i).val)
  let B := Submodule.span E (Set.range b)
  have hr : LinearMap.range g≤ B := by
    rintro _ ⟨x,rfl⟩
    change H.mkQ (f x)∈B
    have hz := layer_zero (hf x)
    generalize f x=y at hz ⊢
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,_,rfl⟩ := hy
      by_cases ht : t≤∑ i,a i
      · have hh : word s a∈H := Submodule.subset_span ⟨a,ht,rfl⟩
        rw [show H.mkQ (word s a)=0 from (Submodule.Quotient.mk_eq_zero H).mpr hh]
        exact B.zero_mem
      by_cases hh : ∃ i,q≤ a i
      · obtain ⟨i,hi⟩ := hh
        rw [show word s a=0 from prod_eq_zero (mem_univ i) (pow_eq_zero_of_le hi (hs i)),map_zero]
        exact B.zero_mem
      push_neg at hh
      let v (i : Fin r) : Fin ((q-1)+1) := ⟨a i,by have := hh i; omega⟩
      have he : d*(∑ i,(v i).val)≤ r*(q-1) := by
        change d*(∑ i,a i)≤ r*(q-1)
        have hle : (∑ i,a i)≤ r*(q-1)/d := by dsimp [t] at ht; omega
        exact (Nat.mul_le_mul_left _ hle).trans (by
          rw [mul_comm]; exact Nat.div_mul_le_self _ _)
      exact Submodule.subset_span ⟨⟨v,he⟩,rfl⟩
    | zero => rw [map_zero]; exact B.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact B.smul_mem c ha
  refine ⟨g.ker,?_,?_⟩
  · have : Module.Finite E B := Module.Finite.span_of_finite E (Set.finite_range b)
    have he := (Submodule.finrank_mono hr).trans (finrank_range_le_card b)
    have hdim := g.finrank_range_add_finrank_ker
    rw [finrank_pi] at hdim
    unfold Leading.codim
    omega
  · intro x hx
    have hm (i : Fin d) : f (x i)∈H :=
      (Submodule.Quotient.mk_eq_zero H).mp (LinearMap.mem_ker.mp (hx i))
    have hprod (J : Finset (Fin d)) : (∏ i∈J,f (x i))∈layer E s (J.card*t) := by
      induction J using Finset.induction_on with
      | empty =>
        have h1 : (1:A)∈layer E s 0 :=
          Submodule.subset_span ⟨0,Nat.zero_le _,by simp [word]⟩
        simpa using h1
      | insert i J hi ih =>
        rw [prod_insert hi,card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
        exact layer_mul (hm i) ih
    have he := hprod univ
    simp only [card_univ,Fintype.card_fin] at he
    refine past_top hs ?_ he
    dsimp [t]
    rw [mul_add,mul_one]
    have hn := Nat.mod_add_div (r*(q-1)) d
    have hrem := Nat.mod_lt (r*(q-1)) hd
    omega

end High

/-- The true base-changed multiplication form is evaluated through
the native tensor product of the extension and the multiplication
field. -/
private def extended (D : L→ₗ[K]K) : E ⊗[K] L →ₗ[E] E :=
  (AlgebraTensorModule.rid K E E).toLinearMap.comp (D.baseChange E)

private theorem extended_eval (D : L→ₗ[K]K) (x : E) (y : L) :
    extended (E:=E) D (x ⊗ₜ[K] y)=algebraMap K E (D y)*x := by
  simp [extended,Algebra.smul_def]

private theorem extended_form (D : L→ₗ[K]K) (b : Basis I K L) (x : Fin d→ I→ E) :
    form (change E (mult D b)) x =
      extended D (∏ i,assemble E ((Algebra.TensorProduct.includeRight : L→ₐ[K]E⊗[K]L) ∘ b) (x i)) := by
  simp only [form,change,TruthMines.Results.SliceProduct.mult,assemble,
    LinearMap.coe_mk,AddHom.coe_mk,Fintype.prod_sum,map_sum]
  refine sum_congr rfl fun f _ => ?_
  have hp : ∏ i,x i (f i) •
      (Algebra.TensorProduct.includeRight : L→ₐ[K]E⊗[K]L) (b (f i)) =
      (∏ i,x i (f i)) • (Algebra.TensorProduct.includeRight : L→ₐ[K]E⊗[K]L)
        (∏ i,b (f i)) := by
    simp only [Algebra.smul_def,prod_mul_distrib,map_prod]
  simp only [Function.comp_apply,hp,map_smul]
  rw [show extended (E:=E) D ((Algebra.TensorProduct.includeRight : L→ₐ[K]E⊗[K]L)
      (∏ i,b (f i)))=algebraMap K E (D (∏ i,b (f i))) by
    change extended (E:=E) D ((1:E) ⊗ₜ[K] (∏ i,b (f i))) = _
    rw [extended_eval,mul_one]]
  rw [smul_eq_mul,mul_comm]

variable {p r : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]

/-- A nilpotent shift inside the native tensor product bounds the
base-changed multiplication form, for an arbitrary finite root basis. -/
private theorem extension_rank_le (φ : L→ₐ[K]E) (e : ℕ)
    (a : Fin r→ K) (u : Fin r→ L) (hu : ∀ i,u i^(p^e)=algebraMap K L (a i))
    (B : Basis (Fin r→ Fin (p^e)) K L) (hB : ∀ m,B m=monomial u m)
    (D : L→ₗ[K]K) (hD : D 1=1) :
    sliceRank (change E (mult (d:=d) D (orderedBasis B)))≤
      d*Fintype.card (Low d r (p^e-1)) := by
  classical
  let q := p^e
  have hq : 0<q := pow_pos (Fact.out : p.Prime).pos _
  let b := orderedBasis B
  have hue (i : Fin r) : (φ (u i))^(p^e)=algebraMap K E (a i) := by
    rw [← map_pow,hu,AlgHom.commutes]
  let right : L→ₐ[K](E ⊗[K] L) := Algebra.TensorProduct.includeRight
  let shift (i : Fin r) : E ⊗[K] L := right (u i) - algebraMap E (E ⊗[K] L) (φ (u i))
  have hi : Function.Injective (algebraMap E (E ⊗[K] L)) := by
    intro x y he
    have hh := congrArg (extended (E:=E) D) he
    simpa [Algebra.TensorProduct.algebraMap_apply,extended_eval,hD] using hh
  letI : CharP (E ⊗[K] L) p := charP_of_injective_algebraMap hi p
  have hShift (i : Fin r) : shift i^q=0 := by
    change (right (u i) - algebraMap E (E ⊗[K] L) (φ (u i)))^(p^e)=0
    rw [sub_pow_char_pow, ← map_pow,← map_pow,hu,hue,AlgHom.commutes,← IsScalarTower.algebraMap_apply K E (E ⊗[K] L),sub_self]
  let f := assemble E (right ∘ b)
  let S := Algebra.adjoin E (Set.range shift)
  have huS (i : Fin r) : right (u i)∈S := by
    have hs : shift i∈S := Algebra.subset_adjoin ⟨i,rfl⟩
    have he : shift i + algebraMap E (E ⊗[K] L) (φ (u i))=right (u i) :=
      sub_add_cancel _ _
    exact he ▸ S.add_mem hs (S.algebraMap_mem (φ (u i)))
  have hBmem (j : Fin (q^r)) : right (b j)∈S := by
    change right (orderedBasis B j)∈S
    rw [orderedBasis_apply,hB,monomial,map_prod]
    exact S.prod_mem fun i _ => by rw [map_pow]; exact S.pow_mem (huS i) _
  have hf (x : Fin (q^r)→ E) : f x∈S := by
    change (∑ j,x j • right (b j))∈S
    exact S.sum_mem fun j _ => S.smul_mem (hBmem j) (x j)
  obtain ⟨U,hU,hzero⟩ := high_space (d:=d) (NeZero.pos d) hq shift hShift f hf
  apply sliceRank_le
  refine ⟨fun _ => U,?_ ,?_⟩
  · intro x hx
    change form (change E (mult D b)) x=0
    rw [extended_form]
    change extended D (∏ i,f (x i))=0
    rw [hzero x hx,map_zero]
  · simpa [cost,Leading.codim] using Nat.mul_le_mul_left d hU

/-- The lower bound witnesses are genuine tensors on all q^r basis
vectors, and retain positive rank after extension. -/
theorem witness [IsAlgClosed E] (hd : 3≤ d)
    (hr : finrank (powerSubfield K p) K=p^r) (e : ℕ) :
    ∃ T : (Fin d→ Fin ((p^e)^r))→ K,
      (p^e)^r≤ sliceRank T ∧ 0<sliceRank (change E T) ∧
      sliceRank (change E T)≤ d*Fintype.card (Low d r (p^e-1)) := by
  classical
  let q := p^e
  have hq : 0<q := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨a,ha⟩ := exists_p_expansion p r hr
  obtain ⟨u,B,hu,hB⟩ := root_basis (E:=E) a ha e
  let R := rootField K E p e
  let b := orderedBasis B
  obtain ⟨D,hD⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1:R)≠0)
  let T := mult (d:=d) D b
  have hground : q^r≤ sliceRank T := by simpa using ground_full (by omega) D hD b
  have hpos : 0<sliceRank (change E T) := by
    let x (i : Fin d) := b.equivFun (1:R)
    have hx : form T x=1 := by simp [T,eval_mult,x,hD]
    apply rank_pos_of_eval (change E T) (fun i => Core.Algebra.TensorStrength.embed E (x i))
    rw [Common.map_form,hx,map_one]
    exact one_ne_zero
  have huR (i : Fin r) : u i^(p^e)=algebraMap K R (a i) := Subtype.ext (hu i)
  exact ⟨T,hground,hpos,extension_rank_le (d:=d) R.val e a u huR B hB D hD⟩

/-- Choose a sufficiently large Frobenius power to approach the
matching-volume lower constant. -/
theorem lower [IsAlgClosed E] (hd : 3≤ d)
    (hr : finrank (powerSubfield K p) K=p^r)
    (c : ℝ) (hc : c<1/((d:ℝ)*tailVolume d r)) :
    ∃ (N : ℕ) (T : (Fin d→ Fin N)→ K), 0<N ∧
      0<sliceRank (change E T) ∧ c*(sliceRank (change E T):ℝ)<(sliceRank T:ℝ) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast NeZero.pos d
  have hV := tail_pos (r:=r) (NeZero.pos d)
  have hlim : c*((d:ℝ)*tailVolume d r)<1 :=
    (lt_div_iff₀ (mul_pos hd' hV)).mp hc
  have hT := (Upper.mesh_limit (p:=p) (r:=r) (NeZero.pos d)).const_mul (c*(d:ℝ))
  have hlt : ∀ᶠ e : ℕ in atTop,c*(d:ℝ)*fraction d r (p^e-1)<1 :=
    hT.eventually (gt_mem_nhds (by simpa [mul_assoc] using hlim))
  obtain ⟨e,he⟩ := eventually_atTop.mp hlt
  have hq : 0<p^e := pow_pos (Fact.out : p.Prime).pos _
  have hN : 0<(p^e)^r := pow_pos hq _
  obtain ⟨T,hground,hpositive,hupper⟩ := witness (E:=E) hd hr e
  refine ⟨_,T,hN,hpositive,?_⟩
  by_cases hcn : 0≤ c
  · have he' := he e le_rfl
    unfold fraction at he'
    have hqm : (p^e-1:ℕ)+1=p^e := by omega
    rw [show ((p^e-1:ℕ):ℝ)+1=(p^e:ℕ) by exact_mod_cast hqm,← Nat.cast_pow,
      ← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast hN)] at he'
    calc
      c*(sliceRank (change E T):ℝ) ≤ c*((d*Fintype.card (Low d r (p^e-1)):ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hupper) hcn
      _ < ((p^e)^r:ℕ) := by
        rw [Nat.cast_mul,← mul_assoc]
        simpa only [one_mul] using he'
      _ ≤ (sliceRank T:ℝ) := by exact_mod_cast hground
  · exact (mul_neg_of_neg_of_pos (lt_of_not_ge hcn) (by exact_mod_cast hpositive)).trans_le
      (Nat.cast_nonneg _)

end
end TruthMines.Results.SharpInseparableSlice.Lower
