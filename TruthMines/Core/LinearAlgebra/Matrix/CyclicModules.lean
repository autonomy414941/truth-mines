/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Ordered cyclic decomposition over a polynomial PID

We use the native PID module structure theorem and improve its unordered
cyclic factors by a two-factor Bézout equivalence. The construction works
directly with the cyclic polynomial quotient modules, not a matrix Smith
algorithm. 
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Polynomial

namespace TruthMines.Core.LinearAlgebra.CyclicModules

variable {K : Type*} [Field K]

local instance : DecidableEq K := Classical.decEq K

local instance : StrongNormalizationMonoid K where
  normUnit a := if h : a = 0 then 1 else (Units.mk0 a h)⁻¹
  normUnit_zero := by simp
  normUnit_mul ha hb := by
    apply Units.ext
    simp [ha,hb,mul_ne_zero ha hb,mul_comm]
  normUnit_coe_units u := by
    apply Units.ext
    simp [u.ne_zero]


/-- A polynomial cyclic module, using the existing ideal quotient. -/
abbrev Block (p : K[X]) := K[X] ⧸ Ideal.span {p}

private abbrev blockMk (p : K[X]) : K[X] →+* Block p := Ideal.Quotient.mk _

private theorem blockMk_eq_zero {p t : K[X]} : blockMk p t = 0 ↔ p ∣ t :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem blockMk_surjective {p : K[X]} : Function.Surjective (blockMk p) :=
  Ideal.Quotient.mk_surjective

private def factorMap (p q c : K[X]) (h : q ∣ p*c) :
    Block p →ₗ[K[X]] Block q :=
  Submodule.liftQSpanSingleton p
    (LinearMap.toSpanSingleton _ _ (blockMk q c)) (by
      change blockMk q (p*c) = 0
      exact blockMk_eq_zero.mpr h)

@[simp] private theorem factorMap_mk (p q c : K[X]) (h : q ∣ p*c) (x : K[X]) :
    factorMap p q c h (blockMk p x) = blockMk q (x*c) := rfl

/-- Two cyclic factors may be replaced by their common divisor and common
multiple, preserving the module over the original polynomial ring. -/
private def bezoutFactorEquiv (d a b u v : K[X]) (h : u*a + v*b = 1) :
    (Block (d*a) × Block (d*b)) ≃ₗ[K[X]]
      Block d × Block (d*a*b) := by
  let f : Block (d*a) × Block (d*b) →ₗ[K[X]]
      Block d × Block (d*a*b) :=
    (LinearMap.coprod
      (factorMap (d*a) d u ⟨a*u,by ring⟩)
      (factorMap (d*b) d v ⟨b*v,by ring⟩)).prod
    (LinearMap.coprod
      (factorMap (d*a) (d*a*b) (-b) ⟨-1,by ring⟩)
      (factorMap (d*b) (d*a*b) a ⟨1,by ring⟩))
  let g : Block d × Block (d*a*b) →ₗ[K[X]]
      Block (d*a) × Block (d*b) :=
    (LinearMap.coprod
      (factorMap d (d*a) a ⟨1,by ring⟩)
      (factorMap (d*a*b) (d*a) (-v) ⟨-(b*v),by ring⟩)).prod
    (LinearMap.coprod
      (factorMap d (d*b) b ⟨1,by ring⟩)
      (factorMap (d*a*b) (d*b) u ⟨a*u,by ring⟩))
  have hf (x y : K[X]) :
      f (blockMk (d*a) x,blockMk (d*b) y) =
        (blockMk d (x*u+y*v),blockMk (d*a*b) (x*(-b)+y*a)) := by
    apply Prod.ext <;> simp only [f,LinearMap.prod_apply,Function.prod_apply,LinearMap.coprod_apply,
      factorMap_mk,← map_add]
  have hg (x y : K[X]) :
      g (blockMk d x,blockMk (d*a*b) y) =
        (blockMk (d*a) (x*a+y*(-v)),blockMk (d*b) (x*b+y*u)) := by
    apply Prod.ext <;> simp only [g,LinearMap.prod_apply,Function.prod_apply,LinearMap.coprod_apply,
      factorMap_mk,← map_add]
  refine LinearEquiv.ofLinearMap (f:=f) (g:=g) ?_ ?_
  · apply LinearMap.ext
    intro x
    rcases x with ⟨x,y⟩
    obtain ⟨p,rfl⟩ := blockMk_surjective x
    obtain ⟨q,rfl⟩ := blockMk_surjective y
    rw [LinearMap.comp_apply, hg p q, hf (p*a+q*(-v)) (p*b+q*u)]
    apply Prod.ext
    · exact congrArg (blockMk d) (show (p*a+q*(-v))*u+(p*b+q*u)*v=p by
        linear_combination p*h)
    · exact congrArg (blockMk (d*a*b)) (show (p*a+q*(-v))*(-b)+(p*b+q*u)*a=q by
        linear_combination q*h)
  · apply LinearMap.ext
    intro x
    rcases x with ⟨x,y⟩
    obtain ⟨p,rfl⟩ := blockMk_surjective x
    obtain ⟨q,rfl⟩ := blockMk_surjective y
    rw [LinearMap.comp_apply, hf p q, hg (p*u+q*v) (p*(-b)+q*a)]
    apply Prod.ext
    · exact congrArg (blockMk (d*a)) (show (p*u+q*v)*a+(p*(-b)+q*a)*(-v)=p by
        linear_combination p*h)
    · exact congrArg (blockMk (d*b)) (show (p*u+q*v)*b+(p*(-b)+q*a)*u=q by
        linear_combination q*h)

/-- Bézout consolidation of two nonzero polynomial cyclic factors. -/
private theorem gcdLcmEquiv (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    Nonempty ((Block p × Block q) ≃ₗ[K[X]]
      Block (gcd p q) × Block (lcm p q)) := by
  classical
  let d := gcd p q
  obtain ⟨a,ha : p = d*a⟩ := gcd_dvd_left p q
  obtain ⟨b,hb : q = d*b⟩ := gcd_dvd_right p q
  obtain ⟨u,v,huv : d = p*u+q*v⟩ := exists_gcd_eq_mul_add_mul p q
  have hd : d ≠ 0 := by intro he; rw [he,zero_mul] at ha; exact hp.ne_zero ha
  have h : u*a + v*b = 1 := by
    apply mul_left_cancel₀ hd
    calc
      _ = (d*a)*u + (d*b)*v := by ring
      _ = p*u + q*v := by rw [← ha,← hb]
      _ = _ := by rw [mul_one]; exact huv.symm
  have hprod : d * lcm p q = p * q :=
    (gcd_mul_lcm p q).eq_of_normalized
      (by rw [normalize_mul]; exact congrArg₂ (· * ·) (normalize_gcd p q) (normalize_lcm p q))
      (hp.mul hq).normalize_eq_self
  have hl : lcm p q = d*a*b := by
    apply mul_left_cancel₀ hd
    calc
      _ = p*q := hprod
      _ = (d*a)*(d*b) := congrArg₂ (· * ·) ha hb
      _ = _ := by ring
  let e := bezoutFactorEquiv d a b u v h
  rw [← hl,← ha,← hb] at e
  refine ⟨?_⟩
  change (Block p × Block q) ≃ₗ[K[X]] Block d × Block (lcm p q)
  exact e
/-- A finite product of native polynomial cyclic modules. -/
abbrev Blocks (l : List K[X]) := ∀ i : Fin l.length, Block (l.get i)

/-- The monic invariant factors, in decreasing divisibility order,
with the zero-dimensional unit factors omitted. -/
def Ordered (l : List K[X]) : Prop :=
  (∀ p ∈ l, p.Monic ∧ p ≠ 1) ∧ l.Pairwise (fun p q => q ∣ p)

/-- Split the first factor of an actual finite product of cyclic modules. -/
def consEquiv (p : K[X]) (l : List K[X]) :
    Blocks (p::l) ≃ₗ[K[X]] (Block p × Blocks l) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext i
      change Fin.cons (α := fun j : Fin (l.length+1) => Block ((p::l).get j)) x.1 x.2 i.succ = _
      exact Fin.cons_succ _ _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem block_one_subsingleton : Subsingleton (Block (1 : K[X])) := by
  constructor
  intro x y
  have hx : ∀ x : Block (1 : K[X]), x = 0 := by
    intro x
    obtain ⟨p,rfl⟩ := blockMk_surjective x
    exact blockMk_eq_zero.mpr (one_dvd p)
  rw [hx x,hx y]

private def insertFactor (p : K[X]) : List K[X] → List K[X]
  | [] => if p = 1 then [] else [p]
  | q::l => if p = 1 then q::l else lcm p q :: insertFactor (gcd p q) l

private theorem insertFactor_dvd (p b : K[X]) (l : List K[X])
    (hp : p ∣ b) (hl : ∀ q ∈ l, q ∣ b) :
    ∀ r ∈ insertFactor p l, r ∣ b := by
  induction l generalizing p with
  | nil =>
      by_cases he : p = 1 <;> simp [insertFactor,he,hp]
  | cons q l ih =>
      by_cases he : p = 1
      · simpa [insertFactor,he] using hl
      rw [insertFactor,ite_eq_right he]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact lcm_dvd hp (hl _ (by simp))
      · exact ih _ ((gcd_dvd_left _ _).trans hp) (fun r hr => hl r (by simp [hr])) _ hr

private theorem gcd_monic (p q : K[X]) (hp : p.Monic) :
    (gcd p q).Monic :=
  normalize_gcd p q ▸ monic_normalize (gcd_ne_zero_of_left hp.ne_zero)

private theorem lcm_monic (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    (lcm p q).Monic :=
  normalize_lcm p q ▸ monic_normalize (lcm_ne_zero_iff.mpr ⟨hp.ne_zero,hq.ne_zero⟩)

private theorem insertFactor_ordered (p : K[X]) (l : List K[X])
    (hp : p.Monic) (hl : Ordered l) : Ordered (insertFactor p l) := by
  induction l generalizing p with
  | nil =>
      by_cases h : p = 1 <;> simp [insertFactor,h,Ordered,hp]
  | cons q l ih =>
      by_cases h : p = 1
      · simpa [insertFactor,h] using hl
      have hm := (hl.1 q (by simp)).1
      have ht : Ordered l := ⟨fun u hu => hl.1 u (by simp [hu]),
        (List.pairwise_cons.mp hl.2).2⟩
      have hr := ih _ (gcd_monic p q hp) ht
      have hne : lcm p q ≠ 1 := by
        intro he
        have hd : p ∣ 1 := he ▸ dvd_lcm_left p q
        exact h (dvd_antisymm_of_normalize_eq hp.normalize_eq_self normalize_one hd (one_dvd _))
      rw [insertFactor,ite_eq_right h]
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hr.2⟩⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨lcm_monic p q hp hm,hne⟩
        · exact hr.1 u hu
      · exact insertFactor_dvd _ _ _ ((gcd_dvd_left _ _).trans (dvd_lcm_left p q))
          (fun r hr => ((List.pairwise_cons.mp hl.2).1 r hr).trans (dvd_lcm_right p q))

private theorem insertFactor_equiv (p : K[X]) (l : List K[X])
    (hp : p.Monic) (hl : Ordered l) :
    Nonempty ((Block p × Blocks l) ≃ₗ[K[X]] Blocks (insertFactor p l)) := by
  induction l generalizing p with
  | nil =>
      by_cases he : p = 1
      · subst p
        let : Subsingleton (Block (1 : K[X])) := block_one_subsingleton
        let : Unique (Block (1 : K[X])) := uniqueOfSubsingleton 0
        rw [insertFactor,ite_eq_left rfl]
        exact ⟨LinearEquiv.uniqueProd⟩
      · rw [insertFactor,ite_eq_right he]
        exact ⟨(consEquiv p []).symm⟩
  | cons q l ih =>
      by_cases he : p = 1
      · subst p
        let : Subsingleton (Block (1 : K[X])) := block_one_subsingleton
        let : Unique (Block (1 : K[X])) := uniqueOfSubsingleton 0
        rw [insertFactor,ite_eq_left rfl]
        exact ⟨LinearEquiv.uniqueProd⟩
      have hm := (hl.1 q (by simp)).1
      have ht : Ordered l := ⟨fun u hu => hl.1 u (by simp [hu]),
        (List.pairwise_cons.mp hl.2).2⟩
      obtain ⟨e⟩ := gcdLcmEquiv p q hp hm
      obtain ⟨f⟩ := ih _ (gcd_monic p q hp) ht
      rw [insertFactor,ite_eq_right he]
      exact ⟨((LinearEquiv.refl _ _).prodCongr (consEquiv q l)) ≪≫ₗ
        (LinearEquiv.prodAssoc K[X] _ _ _).symm ≪≫ₗ
        ((e.trans (LinearEquiv.prodComm _ _ _)).prodCongr (LinearEquiv.refl _ _)) ≪≫ₗ
        (LinearEquiv.prodAssoc K[X] _ _ _) ≪≫ₗ
        ((LinearEquiv.refl _ _).prodCongr f) ≪≫ₗ (consEquiv _ _).symm⟩

private theorem ordered_of_finiteFamily {ι : Type*} [Fintype ι] (p : ι → K[X])
    (hp : ∀ i, (p i).Monic) :
    ∃ l : List K[X], Ordered l ∧ Nonempty ((∀ i, Block (p i)) ≃ₗ[K[X]] Blocks l) := by
  classical
  revert p
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι
  · intro α β _ e ih p hp
    obtain ⟨l,hl,⟨f⟩⟩ := ih (p ∘ e) (fun i => hp (e i))
    exact ⟨l,hl,⟨(LinearEquiv.piCongrLeft K[X] (fun i => Block (p i)) e).symm.trans f⟩⟩
  · intro p hp
    let : Subsingleton (Blocks ([] : List K[X])) := ⟨fun x y => funext fun i => Fin.elim0 i⟩
    exact ⟨[],by simp [Ordered],⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  · intro α _ ih p hp
    obtain ⟨l,hl,⟨e⟩⟩ := ih (p ∘ some) (fun i => hp (some i))
    obtain ⟨f⟩ := insertFactor_equiv (p none) l (hp none) hl
    exact ⟨_,insertFactor_ordered _ l (hp none) hl,
      ⟨(LinearEquiv.piOptionEquivProd K[X]).trans (((LinearEquiv.refl _ _).prodCongr e).trans f)⟩⟩

open scoped DirectSum in
/-- An arbitrary finite torsion module over the polynomial PID has
a cyclic decomposition with monic nonunit ordered invariant factors. -/
theorem exists_orderedBlocks {M : Type*} [AddCommGroup M] [Module K[X] M]
    [Module.Finite K[X] M] (hM : Module.IsTorsion K[X] M) :
    ∃ l : List K[X], Ordered l ∧ Nonempty (M ≃ₗ[K[X]] Blocks l) := by
  classical
  obtain ⟨ι,_,p,hp,k,⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  let q : ι → K[X] := fun i => normalize ((p i)^(k i))
  obtain ⟨l,hl,⟨f⟩⟩ := ordered_of_finiteFamily q
    (fun i => monic_normalize (pow_ne_zero _ (hp i).ne_zero))
  let g : (∀ i, Block ((p i)^(k i))) ≃ₗ[K[X]] (∀ i, Block (q i)) :=
    LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
      (congrArg (fun I : Ideal K[X] => (I : Submodule K[X] K[X]))
        (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize _)))
  exact ⟨l,hl,⟨e.trans (DFinsupp.linearEquivFunOnFintype.trans (g.trans f))⟩⟩

section RankInvariant

variable {M N : Type*} [AddCommGroup M] [Module K[X] M] [Module K M]
  [IsScalarTower K K[X] M] [AddCommGroup N] [Module K[X] N] [Module K N]
  [IsScalarTower K K[X] N]

/-- The polynomial scalar action as an endomorphism of the underlying vector space. -/
def polyAction (M : Type*) [AddCommGroup M] [Module K[X] M] [Module K M]
    [IsScalarTower K K[X] M] (r : K[X]) : M →ₗ[K] M :=
  (LinearMap.lsmul K[X] M r).restrictScalars K

private def actionRank (M : Type*) [AddCommGroup M] [Module K[X] M] [Module K M]
    [IsScalarTower K K[X] M] (r : K[X]) : ℕ :=
  Module.finrank K (polyAction M r).range

private theorem actionRank_equiv (e : M ≃ₗ[K[X]] N) (r : K[X]) :
    actionRank M r = actionRank N r := by
  let f := e.restrictScalars K
  have h : f.toLinearMap.comp (polyAction M r) = (polyAction N r).comp f.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact e.map_smul r x
  unfold actionRank
  rw [← f.finrank_map_eq (polyAction M r).range,← LinearMap.range_comp,h,
    LinearMap.range_comp_of_range_eq_top _ f.range]

private theorem actionRank_prod (r : K[X]) [Module.Finite K M] [Module.Finite K N] :
    actionRank (M × N) r = actionRank M r + actionRank N r := by
  unfold actionRank
  change Module.finrank K ((polyAction M r).prodMap (polyAction N r)).range = _
  rw [LinearMap.range_prodMap,
    ((polyAction M r).range.prodEquiv (polyAction N r).range).finrank_eq,
    Module.finrank_prod]

private theorem block_actionRank_zero (p q : K[X]) (hq : q.Monic) :
    actionRank (Block q) p = 0 ↔ q ∣ p := by
  let : Module.Finite K (Block q) := hq.finite_quotient
  unfold actionRank
  constructor
  · intro h
    have hs : Subsingleton (polyAction (Block q) p).range := Module.finrank_zero_iff.mp h
    have he := congrArg Subtype.val
      (Subsingleton.elim (⟨polyAction (Block q) p 1,⟨1,rfl⟩⟩ :
        (polyAction (Block q) p).range) 0)
    have hm : blockMk q p = 0 := by
      change blockMk q (p*1) = 0 at he
      simpa only [mul_one] using he
    exact blockMk_eq_zero.mp hm
  · intro h
    have hz : polyAction (Block q) p = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨t,rfl⟩ := blockMk_surjective x
      change blockMk q (p*t) = 0
      exact blockMk_eq_zero.mpr (dvd_mul_of_dvd_left h t)
    rw [hz,LinearMap.range_zero,finrank_bot]

private def rankSum (r : K[X]) (l : List K[X]) : ℕ :=
  (l.map (fun q => actionRank (Block q) r)).sum

private theorem blocks_finite (l : List K[X]) (hl : ∀ q ∈ l, q.Monic) :
    Module.Finite K (Blocks l) := by
  let : ∀ i : Fin l.length, Module.Finite K (Block (l.get i)) :=
    fun i => (hl _ (List.get_mem _ _)).finite_quotient
  infer_instance

private theorem rankSum_eq_actionRank (l : List K[X]) (hl : ∀ q ∈ l, q.Monic)
    (r : K[X]) : rankSum r l = actionRank (Blocks l) r := by
  induction l with
  | nil =>
      let : Subsingleton (Blocks ([] : List K[X])) :=
        ⟨fun x y => funext fun i => Fin.elim0 i⟩
      let : Module.Finite K (Blocks ([] : List K[X])) := blocks_finite [] (by simp)
      simp only [rankSum,List.map_nil,List.sum_nil]
      exact ((Module.finrank_zero_iff (R:=K) (M:=(polyAction (Blocks ([] : List K[X])) r).range)).mpr inferInstance).symm
  | cons q l ih =>
      have hm : ∀ t ∈ l, t.Monic := fun t ht => hl t (by simp [ht])
      let : Module.Finite K (Block q) := (hl q (by simp)).finite_quotient
      let : Module.Finite K (Blocks l) := blocks_finite l hm
      rw [actionRank_equiv (consEquiv q l),actionRank_prod]
      change actionRank (Block q) r + rankSum r l = _
      rw [ih hm]

private theorem rankSum_zero_iff (l : List K[X]) (hl : ∀ q ∈ l, q.Monic)
    (r : K[X]) : rankSum r l = 0 ↔ ∀ q ∈ l, q ∣ r := by
  induction l with
  | nil => simp [rankSum]
  | cons q l ih =>
      have hm : ∀ t ∈ l, t.Monic := fun t ht => hl t (by simp [ht])
      change actionRank (Block q) r + rankSum r l = 0 ↔ _
      rw [Nat.add_eq_zero_iff,block_actionRank_zero r q (hl q (by simp)),ih hm]
      simp only [List.mem_cons,forall_eq_or_imp]

private theorem rankSum_zero_iff_head (q : K[X]) (l : List K[X])
    (hl : Ordered (q::l)) (r : K[X]) : rankSum r (q::l) = 0 ↔ q ∣ r := by
  rw [rankSum_zero_iff _ (fun p hp => (hl.1 p hp).1)]
  exact ⟨fun h => h q (by simp),fun h p hp => by
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h
    · exact ((List.pairwise_cons.mp hl.2).1 p hm).trans h⟩

private theorem ordered_eq_of_rankSum (l k : List K[X]) (hl : Ordered l) (hk : Ordered k)
    (h : ∀ r, rankSum r l = rankSum r k) : l = k := by
  induction l generalizing k with
  | nil =>
      cases k with
      | nil => rfl
      | cons q k =>
          have hd : q ∣ 1 := (rankSum_zero_iff_head q k hk 1).mp ((h 1).symm)
          exact ((hk.1 q (by simp)).2
            (dvd_antisymm_of_normalize_eq (hk.1 q (by simp)).1.normalize_eq_self normalize_one hd
              (one_dvd _))).elim
  | cons p l ih =>
      cases k with
      | nil =>
          have hd : p ∣ 1 := (rankSum_zero_iff_head p l hl 1).mp (h 1)
          exact ((hl.1 p (by simp)).2
            (dvd_antisymm_of_normalize_eq (hl.1 p (by simp)).1.normalize_eq_self normalize_one hd
              (one_dvd _))).elim
      | cons q k =>
          have hpq : p ∣ q := (rankSum_zero_iff_head p l hl q).mp
            ((h q).trans ((rankSum_zero_iff_head q k hk q).mpr dvd_rfl))
          have hqp : q ∣ p := (rankSum_zero_iff_head q k hk p).mp
            ((h p).symm.trans ((rankSum_zero_iff_head p l hl p).mpr dvd_rfl))
          have he := dvd_antisymm_of_normalize_eq (hl.1 p (by simp)).1.normalize_eq_self
            (hk.1 q (by simp)).1.normalize_eq_self hpq hqp
          subst q
          congr 1
          apply ih k
          · exact ⟨fun t ht => hl.1 t (by simp [ht]),(List.pairwise_cons.mp hl.2).2⟩
          · exact ⟨fun t ht => hk.1 t (by simp [ht]),(List.pairwise_cons.mp hk.2).2⟩
          · intro r
            have hh := h r
            change actionRank (Block p) r + rankSum r l =
                actionRank (Block p) r + rankSum r k at hh
            exact Nat.add_left_cancel hh

/-- The monic ordered nonunit invariant factors are uniquely determined
by the polynomial module itself. The proof recovers the leading factor
from the vanishing of the ranks of polynomial scalar operators, then
subtracts the common cyclic summand's contribution. -/
theorem orderedBlocks_unique (l k : List K[X]) (hl : Ordered l) (hk : Ordered k)
    (e : Blocks l ≃ₗ[K[X]] Blocks k) : l = k := by
  apply ordered_eq_of_rankSum l k hl hk
  intro r
  rw [rankSum_eq_actionRank l (fun q hq => (hl.1 q hq).1),
    rankSum_eq_actionRank k (fun q hq => (hk.1 q hq).1)]
  exact actionRank_equiv e r

end RankInvariant

end TruthMines.Core.LinearAlgebra.CyclicModules
