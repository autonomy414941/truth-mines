module

public import TruthMines.Results.EDSAbelianUnits.TransportCount

/-! Floating source plans for one fixed Abelian output chart. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.FactorLock

open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSAbelianUnits.Refined
open TruthMines.Results.EDSAbelianUnits.TransportCount
open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartFactors
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.ChartCycle
open TruthMines.Results.EDSAbelianUnits.FactorShape
open TruthMines.Results.EDSAbelianUnits.Support
open scoped BigOperators

variable {P C I D A G : Type*} [CommGroup G] [AddCommGroup D]
variable (M : Model P C I D A) (b : C) (T : Atlas G (Fibre M b) I D)
variable [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C]
variable (hRead : ∀ p : Fibre M b, ∀ i : I, T.act.read p i = M.read p.val i)

structure Plan where
  src : C
  word : List A
  lands : ∀ x : P, M.part x = src → M.part (run M word x) = b

def Image (U : Plan M b) : Finset P := img M U.src U.word

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
theorem image_nonempty (U : Plan M b) : (Image M b U).Nonempty :=
  nonempty_img M U.src U.word

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
theorem image_lands {U : Plan M b} {x : P} (hx : x ∈ Image M b U) : M.part x = b := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact U.lands y (Finset.mem_filter.mp hy).2

def atTarget (x : P) : Fibre M b := if h : M.part x = b then ⟨x,h⟩ else T.base

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
theorem atTarget_eq {U : Plan M b} {x : P} (hx : x ∈ Image M b U) :
    atTarget M b T x = ⟨x,image_lands M b hx⟩ := by simp [atTarget,image_lands M b hx]

abbrev Proj (o : Leaf T) (x : P) := project T.act o.val (atTarget M b T x)

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
include hRead in
theorem proj_read {U : Plan M b} {x : P} (hx : x ∈ Image M b U) (o : Leaf T)
    (i : FactorName T.act o.val) :
    ChartFactors.read T.act o.val (Proj M b T o x) i = M.read x i.val := by
  rw [read_project, hRead, atTarget_eq M b T hx]

def Locked (U : Plan M b) (o : Leaf T) : Prop :=
  ∀ x y : P, x ∈ Image M b U → y ∈ Image M b U → Proj M b T o x = Proj M b T o y

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
theorem locked_mono {U V : Plan M b} (hi : Image M b V ⊆ Image M b U)
    {o : Leaf T} (h : Locked M b T U o) : Locked M b T V o :=
  fun x y hx hy => h x y (hi hx) (hi hy)

def Proper (U : Plan M b) (o : Leaf T) : Prop :=
  ∃ z : Factor T.act o.val, ∀ x ∈ Image M b U, Proj M b T o x ≠ z

def Drop (U : Plan M b) (j : I) : Prop :=
  ∀ x y : P, x ∈ Image M b U → y ∈ Image M b U → M.read x j = M.read y j

omit [AddCommGroup D] [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C] in
theorem path_mem_end {W : P → Prop} {i : I} {x y : P} (hx : W x)
    (h : AvoidPath M W i x y) : W y := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.choose_spec.2.2.1

omit [AddCommGroup D] [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C] in
theorem path_read_eq {W : P → Prop} {i : I} {x y : P}
    (h : AvoidPath M W i x y) : M.read x i = M.read y i := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨j,hji,_,_,_,hh⟩ := h
    exact ih.trans (hh i hji.symm)

omit [AddCommGroup D] in
theorem cut (hU : UniqueOutput M) (hC : Connected M)
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none)
    (U : Plan M b) (j : I) {x : P} (hx : x ∈ Image M b U)
    (hVar : ∃ y z, y ∈ Image M b U ∧ z ∈ Image M b U ∧ M.read y j ≠ M.read z j) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ ∀ y ∈ Image M b V,
        AvoidPath M (fun q => q ∈ Image M b U) j x y := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  have hp' := (Finset.mem_filter.mp hp).2
  have hVar' : ∃ y z : P, M.part y = U.src ∧ M.part z = U.src ∧
      M.read (run M U.word y) j ≠ M.read (run M U.word z) j := by
    obtain ⟨y,z,hy,hz,hne⟩ := hVar
    obtain ⟨p₁,hp₁,hyEq⟩ := Finset.mem_image.mp hy
    obtain ⟨p₂,hp₂,hzEq⟩ := Finset.mem_image.mp hz
    exact ⟨p₁,p₂,(Finset.mem_filter.mp hp₁).2,(Finset.mem_filter.mp hp₂).2,
      by simpa only [hyEq,hzEq] using hne⟩
  obtain ⟨c,w,hw,hr⟩ := prepend_into_image_component M hU hC hreset U.src U.word p hp' j hVar'
  let V : Plan M b := ⟨c,w++U.word,fun q hq =>
    (same_part_avoid M (hr q hq)).symm.trans (U.lands p hp')⟩
  have hPath : ∀ y ∈ Image M b V,
      AvoidPath M (fun q => q ∈ Image M b U) j (run M U.word p) y := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact hr q (Finset.mem_filter.mp hq).2
  exact ⟨V,by simp only [V,List.length_append]; omega,
    fun y hy => path_mem_end M hx (hPath y hy),hPath⟩

omit [AddCommGroup D] [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C] in
theorem run_plain (hU : UniqueOutput M) {X Y : P → Prop} (w : List A)
    (hs : ∀ x, X x → Y (run M w x)) {x y : P}
    (h : Relation.ReflTransGen (PlainEdge M X) x y) :
    Relation.ReflTransGen (PlainEdge M Y) (run M w x) (run M w y) := by
  induction w generalizing X x y with
  | nil =>
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ he ih =>
      obtain ⟨k,hu,hv,hp,hr⟩ := he
      exact ih.tail ⟨k,hs u hu,hs v hv,hp,hr⟩
  | cons a w ih =>
    let X' : P → Prop := fun z => ∃ p, X p ∧ M.step a p = z
    have hs' : ∀ p, X' p → Y (run M w p) := by
      rintro p ⟨q,hq,rfl⟩
      exact hs q hq
    apply ih (X:=X') hs'
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ he hInd =>
      obtain ⟨k,hk⟩ := he
      rcases step_edge M hU a (V:=X') (fun x hx => ⟨x,hx,rfl⟩) hk with eq | ⟨k',_,hk'⟩
      · rwa [← eq]
      · exact hInd.tail ⟨k',hk'⟩

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
theorem image_connected (hU : UniqueOutput M) (hC : Connected M)
    {U : Plan M b} {x y : P} (hx : x ∈ Image M b U) (hy : y ∈ Image M b U) :
    Relation.ReflTransGen (PlainEdge M (fun q => q ∈ Image M b U)) x y := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  exact run_plain M hU U.word (fun z hz => Finset.mem_image.mpr
    ⟨z,by simp [cloud,show M.part z = M.part p from hz,hp'],rfl⟩)
    (hC p q (hq'.trans hp'.symm))

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
include hRead in
theorem projection_edge {U : Plan M b} {x y : P} (hx : x ∈ Image M b U) (hy : y ∈ Image M b U)
    (o : Leaf T) (i : I) (hi : ∀ k, k ≠ i → M.read x k = M.read y k) :
    Proj M b T o x = Proj M b T o y ∨
      ∃ (k : FactorName T.act o.val), k.val = i ∧
        ∀ l, l ≠ k → ChartFactors.read T.act o.val (Proj M b T o x) l = ChartFactors.read T.act o.val (Proj M b T o y) l := by
  classical
  by_cases he : name T.act i = o.val
  · right
    refine ⟨⟨i,he⟩,rfl,fun l hl => ?_⟩
    rw [proj_read M b T hRead hx,proj_read M b T hRead hy]
    exact hi _ (fun h => hl (Subtype.ext h))
  · left
    apply read_injective T.act o.val
    funext k
    rw [proj_read M b T hRead hx,proj_read M b T hRead hy]
    exact hi _ (fun hk => he (hk ▸ k.property))

omit [AddCommGroup D] [DecidableEq D] [Fintype I] [Fintype C] in
include hRead in
theorem clique_locked_of_drop {U : Plan M b} {j : I} (hj : LiveName T j)
    (hS : Subsingleton (FactorName T.act (leafOf T hj).val))
    (h : Drop M b U j) : Locked M b T U (leafOf T hj) := by
  intro x y hx hy
  apply read_injective T.act (leafOf T hj).val
  funext k
  rw [proj_read M b T hRead hx,proj_read M b T hRead hy]
  have hk : k.val = j := congrArg Subtype.val (hS.elim k ⟨j,rfl⟩)
  rw [hk]
  exact h x y hx hy

omit [AddCommGroup D] [Fintype I] [Fintype C] in
include hRead in
theorem proper_of_drop {U : Plan M b} {j : I} (hj : LiveName T j)
    (h : Drop M b U j) : Proper M b T U (leafOf T hj) := by
  classical
  obtain ⟨x,hx⟩ := image_nonempty M b U
  have hjCopy := hj
  obtain ⟨p,q,hne⟩ := hjCopy
  have hex : ∃ z : Fibre M b, T.act.read z j ≠ M.read x j := by
    by_cases hEq : T.act.read p j = M.read x j
    · exact ⟨q,fun e => hne (hEq.trans e.symm)⟩
    · exact ⟨p,hEq⟩
  obtain ⟨z,hz⟩ := hex
  refine ⟨project T.act (leafOf T hj).val z,fun y hy he => hz ?_⟩
  let k : FactorName T.act (leafOf T hj).val := ⟨j,rfl⟩
  have hE := congrArg (fun p => ChartFactors.read T.act (leafOf T hj).val p k) he
  rw [proj_read M b T hRead hy,read_project] at hE
  exact hE.symm.trans (h y x hy hx)

end TruthMines.Results.EDSAbelianUnits.FactorLock

namespace TruthMines.Results.EDSAbelianUnits.FactorLock

open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSAbelianUnits.Refined
open TruthMines.Results.EDSAbelianUnits.TransportCount
open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartFactors
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.ChartCycle
open TruthMines.Results.EDSAbelianUnits.FactorShape
open TruthMines.Results.EDSAbelianUnits.Support
open scoped BigOperators

variable {P C I D A G : Type*} [CommGroup G] [AddCommGroup D]
variable (M : Model P C I D A) (b : C) (T : Atlas G (Fibre M b) I D)
variable [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C]
variable (hRead : ∀ p : Fibre M b, ∀ i : I, T.act.read p i = M.read p.val i)
variable [Fintype (Fibre M b)] [Nonempty I]

noncomputable def backName (o : Leaf T) (Y : Cycle (factorAction T.act o.val))
    (v : Factor T.act o.val) : FactorName T.act o.val :=
  edgeColour (factorAction T.act o.val) (read_injective T.act o.val) Y (Y.succ.symm v)

omit [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C] [Nonempty I] in
theorem back_ne (o : Leaf T) (Y : Cycle (factorAction T.act o.val))
    (v : Factor T.act o.val) :
    ChartFactors.read T.act o.val v (backName M b T o Y v) ≠ ChartFactors.read T.act o.val (Y.succ.symm v) (backName M b T o Y v) := by
  intro h
  have hs := (edgeColour_spec (factorAction T.act o.val) (read_injective T.act o.val) Y (Y.succ.symm v)).1
  change (ChartFactors.read T.act o.val (Y.succ.symm v) (backName M b T o Y v) -
    ChartFactors.read T.act o.val (Y.succ (Y.succ.symm v)) (backName M b T o Y v)) ≠ 0 at hs
  rw [Y.succ.apply_symm_apply, h, sub_self] at hs
  exact hs rfl

omit [Nonempty I] [DecidableEq D] [Fintype I] [Fintype C] in
include hRead in
theorem boundary_step {U : Plan M b} (o : Leaf T) (Y : Cycle (factorAction T.act o.val))
    (v : Factor T.act o.val) {x y : P} (hx : x ∈ Image M b U) (hy : y ∈ Image M b U)
    (hX : Proj M b T o x = v)
    (hSucc : ∀ z ∈ Image M b U, Proj M b T o z ≠ Y.succ v)
    (hPrev : (∀ z ∈ Image M b U, Proj M b T o z ≠ Y.succ.symm v) ∨
      M.read x (backName M b T o Y v).val = M.read y (backName M b T o Y v).val)
    (hEdge : ∃ i, ∀ j, j ≠ i → M.read x j = M.read y j) :
    Proj M b T o y = v := by
  classical
  by_contra hDiff
  have hn : Proj M b T o x ≠ Proj M b T o y := fun h => hDiff (h.symm.trans hX)
  obtain ⟨i,hi⟩ := hEdge
  rcases projection_edge M b T hRead hx hy o i hi with h | ⟨k,hk,hk'⟩
  · exact hn h
  · rcases (Y.adj _ _).1 ⟨hn,k,hk'⟩ with h | h
    · exact hSucc y hy (h.trans (congrArg Y.succ hX))
    · have he : Proj M b T o y = Y.succ.symm v := h.trans (congrArg Y.succ.symm hX)
      rcases hPrev with hNo | hEq
      · exact hNo y hy he
      · have hReadEq := hEq
        rw [← proj_read M b T hRead hx o (backName M b T o Y v),
          ← proj_read M b T hRead hy o (backName M b T o Y v),hX,he] at hReadEq
        exact back_ne M b T o Y v hReadEq

variable (hU : UniqueOutput M) (hC : Connected M)
  (hReset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none)

omit [Nonempty I] in
include hRead hU hC hReset in
theorem cycle_proper_lock (U : Plan M b) (o : Leaf T)
    (Y : Cycle (factorAction T.act o.val)) (hProper : Proper M b T U o) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ Locked M b T V o := by
  classical
  let ProjSet (v : Factor T.act o.val) : Prop := ∃ x ∈ Image M b U, Proj M b T o x = v
  have hN : ∃ v, ProjSet v := by
    obtain ⟨x,hx⟩ := image_nonempty M b U
    exact ⟨_,x,hx,rfl⟩
  have hProper' : ∃ v, ¬ProjSet v := by
    obtain ⟨v,hv⟩ := hProper
    exact ⟨v,fun ⟨x,hx,h⟩ => hv x hx h⟩
  obtain ⟨v,⟨x,hx,hX⟩,hNoSucc⟩ := CycleCut.proper_has_boundary Y.reaches hN hProper'
  have hSucc (z : P) (hz : z ∈ Image M b U) : Proj M b T o z ≠ Y.succ v :=
    fun he => hNoSucc ⟨z,hz,he⟩
  by_cases hPred : ProjSet (Y.succ.symm v)
  · obtain ⟨z,hz,hZ⟩ := hPred
    let j := (backName M b T o Y v).val
    have hne : M.read x j ≠ M.read z j := by
      rw [← proj_read M b T hRead hx o (backName M b T o Y v),
        ← proj_read M b T hRead hz o (backName M b T o Y v),hX,hZ]
      exact back_ne M b T o Y v
    obtain ⟨V,hLen,hSub,hPath⟩ := cut M b hU hC hReset U j hx ⟨x,z,hx,hz,hne⟩
    have along (y : P) (hp : AvoidPath M (fun q => q ∈ Image M b U) j x y) :
        Proj M b T o y = v := by
      induction hp with
      | refl => exact hX
      | @tail q r _ he ih =>
        obtain ⟨i,hi,hq,hr,_,hEq⟩ := he
        exact boundary_step M b T hRead o Y v hq hr ih hSucc
          (Or.inr (hEq j hi.symm)) ⟨i,hEq⟩
    have constant (y : P) (hy : y ∈ Image M b V) : Proj M b T o y = v := along y (hPath y hy)
    exact ⟨V,hLen,hSub,fun y z hy hz => (constant y hy).trans (constant z hz).symm⟩
  · have hNot (z : P) (hz : z ∈ Image M b U) : Proj M b T o z ≠ Y.succ.symm v :=
      fun he => hPred ⟨z,hz,he⟩
    have along (y : P) (hp : Relation.ReflTransGen (PlainEdge M (fun q => q ∈ Image M b U)) x y) :
        Proj M b T o y = v := by
      induction hp with
      | refl => exact hX
      | @tail q r _ he ih =>
        obtain ⟨i,hq,hr,_,hEq⟩ := he
        exact boundary_step M b T hRead o Y v hq hr ih hSucc (Or.inl hNot) ⟨i,hEq⟩
    have constant (y : P) (hy : y ∈ Image M b U) : Proj M b T o y = v :=
      along y (image_connected M b hU hC hx hy)
    exact ⟨U,by omega,fun _ h => h,fun y z hy hz => (constant y hy).trans (constant z hz).symm⟩

omit [Nonempty I] in
include hRead hU hC hReset in
theorem cycle_lock (U : Plan M b) (o : Leaf T)
    (Y : Cycle (factorAction T.act o.val)) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + 2*Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ Locked M b T V o := by
  classical
  by_cases hProper : Proper M b T U o
  · obtain ⟨V,hLen,hSub,hFix⟩ := cycle_proper_lock M b T hRead hU hC hReset U o Y hProper
    exact ⟨V,by omega,hSub,hFix⟩
  · have hFull (v : Factor T.act o.val) : ∃ x ∈ Image M b U, Proj M b T o x = v := by
      by_contra! h
      exact hProper ⟨v,h⟩
    obtain ⟨v,w,hn⟩ := exists_pair_ne (Factor T.act o.val)
    have hne : ∃ k : FactorName T.act o.val, ChartFactors.read T.act o.val v k ≠ ChartFactors.read T.act o.val w k := by
      by_contra! h
      exact hn (read_injective T.act o.val (funext h))
    obtain ⟨k,hk⟩ := hne
    obtain ⟨x,hx,heX⟩ := hFull v
    obtain ⟨y,hy,heY⟩ := hFull w
    have hne' : M.read x k.val ≠ M.read y k.val := by
      rw [← proj_read M b T hRead hx o k,← proj_read M b T hRead hy o k,heX,heY]
      exact hk
    obtain ⟨V,hLen,hSub,hPath⟩ := cut M b hU hC hReset U k.val hx ⟨x,y,hx,hy,hne'⟩
    have hProper' : Proper M b T V o := by
      refine ⟨w,fun z hz he => hk ?_⟩
      rw [← heX,← he,proj_read M b T hRead hx,proj_read M b T hRead (hSub hz)]
      exact path_read_eq M (hPath z hz)
    obtain ⟨W,hw,hSub',hFix⟩ := cycle_proper_lock M b T hRead hU hC hReset V o Y hProper'
    exact ⟨W,by omega,hSub'.trans hSub,hFix⟩

omit [Fintype (Fibre M b)] [Nonempty I] [AddCommGroup D] in
include hRead hU hC hReset in
theorem clique_lock (U : Plan M b) (o : Leaf T) (hS : Subsingleton (FactorName T.act o.val)) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ Locked M b T V o := by
  classical
  by_cases hFix : Locked M b T U o
  · exact ⟨U,by omega,fun _ h => h,hFix⟩
  · have exists_diff : ∃ x y, x ∈ Image M b U ∧ y ∈ Image M b U ∧
        Proj M b T o x ≠ Proj M b T o y := by
      by_contra! h
      exact hFix h
    obtain ⟨x,y,hx,hy,hxy⟩ := exists_diff
    obtain ⟨k⟩ := factorName_nonempty T o.val
    have hne : M.read x k.val ≠ M.read y k.val := by
      intro h
      apply hxy
      apply read_injective T.act o.val
      funext l
      rw [hS.elim l k,proj_read M b T hRead hx,proj_read M b T hRead hy]
      exact h
    obtain ⟨V,hLen,hSub,hPath⟩ := cut M b hU hC hReset U k.val hx ⟨x,y,hx,hy,hne⟩
    refine ⟨V,hLen,hSub,fun u v hu hv => ?_⟩
    apply read_injective T.act o.val
    funext l
    rw [hS.elim l k,proj_read M b T hRead (hSub hu),proj_read M b T hRead (hSub hv)]
    exact (path_read_eq M (hPath u hu)).symm.trans (path_read_eq M (hPath v hv))

omit [Nonempty I] in
include hRead hU hC hReset in
theorem lock_one (U : Plan M b) (o : Leaf T) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + cutCost T o*Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ Locked M b T V o := by
  unfold cutCost
  cases h : ShapeAt T o with
  | clique hS =>
    simpa only [Shape.cost,one_mul] using clique_lock M b T hRead hU hC hReset U o hS
  | cycle Y =>
    simpa only [Shape.cost] using cycle_lock M b T hRead hU hC hReset U o Y

omit [Nonempty I] in
include hRead hU hC hReset in
theorem lock_with_drop (U : Plan M b) {j : I} (hj : LiveName T j) (hDrop : Drop M b U j) :
    ∃ V : Plan M b, V.word.length ≤
        U.word.length + (cutCost T (leafOf T hj)-1)*Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ Locked M b T V (leafOf T hj) := by
  unfold cutCost
  cases h : ShapeAt T (leafOf T hj) with
  | clique hS => exact ⟨U,by simp [Shape.cost],fun _ h => h,clique_locked_of_drop M b T hRead hj hS hDrop⟩
  | cycle Y =>
    simpa only [Shape.cost, show (2:ℕ)-1=1 from rfl, one_mul] using
      cycle_proper_lock M b T hRead hU hC hReset U (leafOf T hj) Y (proper_of_drop M b T hRead hj hDrop)

omit [Nonempty I] in
include hRead hU hC hReset in
theorem lock_set (S : Finset (Leaf T)) (U : Plan M b) :
    ∃ V : Plan M b, V.word.length ≤ U.word.length + (∑ o ∈ S, cutCost T o)*Fintype.card (Refined.Node M) ∧
      Image M b V ⊆ Image M b U ∧ ∀ o ∈ S, Locked M b T V o := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty => exact ⟨U,by simp,fun _ h => h,by simp⟩
  | insert o S ho ih =>
    obtain ⟨V,hv,hSub,hFix⟩ := lock_one M b T hRead hU hC hReset U o
    obtain ⟨W,hw,hSub',hFix'⟩ := ih V
    refine ⟨W,?_,hSub'.trans hSub,fun p hp => ?_⟩
    · rw [Finset.sum_insert ho,Nat.add_mul,← Nat.add_assoc]
      exact hw.trans (Nat.add_le_add_right hv _)
    · rcases Finset.mem_insert.mp hp with rfl | hm
      · exact locked_mono M b T hSub' hFix
      · exact hFix' p hm

include hRead hU hC hReset in
theorem lock_all (U : Plan M b) {j : I} (hj : LiveName T j) (hDrop : Drop M b U j) :
    ∃ V : Plan M b, V.word.length ≤
        U.word.length + ((∑ o : Leaf T, cutCost T o)-1)*Fintype.card (Refined.Node M) ∧
      ∀ x y : P, x ∈ Image M b V → y ∈ Image M b V → x = y := by
  classical
  let o := leafOf T hj
  let S := (Finset.univ : Finset (Leaf T)).erase o
  obtain ⟨V,hv,_,hFix⟩ := lock_with_drop M b T hRead hU hC hReset U hj hDrop
  obtain ⟨W,hw,hSub,hFix'⟩ := lock_set M b T hRead hU hC hReset S V
  have hBudget : (cutCost T o-1) + (∑ o ∈ S, cutCost T o) = (∑ o : Leaf T, cutCost T o)-1 := by
    have hC := Finset.sum_erase_add Finset.univ (cutCost T) (Finset.mem_univ o)
    have hPos : 0 < cutCost T o := by
      rcases Shape.cost_cases _ (ShapeAt T o) with h | h <;>
        (change (ShapeAt T o).cost = _ at h; change 0 < (ShapeAt T o).cost; omega)
    change (∑ o ∈ S,cutCost T o)+cutCost T o = _ at hC
    omega
  refine ⟨W,?_,fun x y hx hy => ?_⟩
  · have hv' := Nat.add_le_add_right hv ((∑ o ∈ S,cutCost T o)*Fintype.card (Refined.Node M))
    have hh := hw.trans hv'
    change W.word.length ≤ U.word.length + (cutCost T o-1)*_ + _ at hh
    rwa [Nat.add_assoc,← Nat.add_mul,hBudget] at hh
  · have eq : liveCart T (atTarget M b T x) = liveCart T (atTarget M b T y) := by
      funext p
      change Proj M b T p x = Proj M b T p y
      by_cases he : p = o
      · subst p
        exact (locked_mono M b T hSub hFix) x y hx hy
      · exact hFix' p (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) x y hx hy
    have eq' := (liveCart T).injective eq
    rwa [atTarget_eq M b T hx,atTarget_eq M b T hy,Subtype.mk.injEq] at eq'

end TruthMines.Results.EDSAbelianUnits.FactorLock
