module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Finite rational boundary steps for extremal row normalization

These lemmas work directly over the rationals; no compactness, numerical
optimization, or real-to-rational approximation is needed. A direction keeps
all specified row equations tight and never lowers the common row value.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Normalization

/-- Move along a rational ray until the first inactive inequality becomes tight.
Previously tight inequalities have zero slope and stay tight. -/
theorem boundary_step {I : Type*} [Fintype I] (a b : I → ℚ)
    (ha : ∀ i, 0≤a i) (flat : ∀ i, a i=0 → b i=0) (down : ∃ i, b i<0) :
    ∃ t : ℚ, 0<t ∧ (∀ i, 0≤a i+t*b i) ∧ ∃ k, 0<a k ∧ a k+t*b k=0 := by
  classical
  let S := Finset.univ.filter fun i => b i<0
  let T := S.image fun i => a i / (-b i)
  have mem (i : I) (h : b i<0) : a i / (-b i) ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  obtain ⟨i,hi⟩ := down
  have nt : T.Nonempty := ⟨_,mem i hi⟩
  let t := T.min' nt
  obtain ⟨k,hk,keq⟩ := Finset.mem_image.mp (T.min'_mem nt)
  have nk : b k<0 := (Finset.mem_filter.mp hk).2
  have ak : 0<a k := lt_of_le_of_ne (ha k) (fun he => ne_of_lt nk (flat k he.symm))
  have ident : a k / (-b k)=t := keq
  have pos : 0<t := ident ▸ div_pos ak (neg_pos.mpr nk)
  refine ⟨t,pos,?_,k,ak,?_⟩
  · intro j
    by_cases neg : b j<0
    · have least : t ≤ a j / (-b j) := T.min'_le _ (mem j neg)
      have bound := (le_div_iff₀ (neg_pos.mpr neg)).mp least
      linarith
    · exact add_nonneg (ha j) (mul_nonneg pos.le (le_of_not_gt neg))
  · have eq := (eq_div_iff (ne_of_gt (neg_pos.mpr nk))).mp ident.symm
    linarith

private theorem negative_coordinate {I : Type*} [Fintype I] {f : I → ℚ}
    (sum : ∑ i, f i = 0) (nzero : f≠0) : ∃ i, f i<0 := by
  by_contra! none
  apply nzero
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j∈Finset.univ) => none j)).mp sum i
    (Finset.mem_univ i)

/-- Fewer independent row equations than coordinates give a nonzero rational
direction preserving their common value. Its sign is chosen to make that value
nondecreasing; some probability coordinate strictly decreases. -/
theorem row_direction {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (A : J → Finset I) (few : Fintype.card J < Fintype.card I) :
    ∃ (g : I → ℚ) (s : ℚ), 0≤s ∧ (∑ i, g i)=0 ∧
      (∀ j, ∑ i∈A j, g i = s) ∧ ∃ i, g i<0 := by
  classical
  let P := (I → ℚ) × ℚ
  let co (i : I) : P →ₗ[ℚ] ℚ := (LinearMap.proj i).comp (LinearMap.fst ℚ _ _)
  let rate : P →ₗ[ℚ] ℚ := LinearMap.snd ℚ _ _
  let total : P →ₗ[ℚ] ℚ := ∑ i, co i
  let row (j : J) : P →ₗ[ℚ] ℚ := (∑ i∈A j, co i) - rate
  let F : P →ₗ[ℚ] ℚ × (J → ℚ) := total.prod (LinearMap.pi row)
  have dim : Module.finrank ℚ (ℚ × (J → ℚ)) < Module.finrank ℚ P := by
    simp [P,Module.finrank_prod]
    omega
  obtain ⟨u,hker,ne⟩ := ((LinearMap.ker F).ne_bot_iff.mp) (LinearMap.ker_ne_bot_of_finrank_lt (f:=F) dim)
  have zero := LinearMap.mem_ker.mp hker
  obtain ⟨g,s⟩ := u
  have co_eval (i : I) : co i (g,s)=g i := rfl
  have rate_eval : rate (g,s)=s := rfl
  have hsum : (∑ i, g i)=0 := by
    have h : total (g,s)=0 := congrArg Prod.fst zero
    simpa only [total,LinearMap.sum_apply,co_eval] using h
  have rows (j : J) : ∑ i∈A j, g i = s := by
    have h : row j (g,s)=0 := congrFun (congrArg Prod.snd zero) j
    simpa only [row,LinearMap.sub_apply,LinearMap.sum_apply,co_eval,rate_eval,sub_eq_zero] using h
  have gn : g≠0 := by
    rintro rfl
    have sz : s=0 := by simpa using (rows (Classical.choice ‹Nonempty J›)).symm
    exact ne (by subst s; rfl)
  by_cases spos : 0≤s
  · exact ⟨g,s,spos,hsum,rows,negative_coordinate hsum gn⟩
  · have sum' : ∑ i, (-g) i = 0 := by simp [hsum]
    have gn' : -g≠0 := neg_ne_zero.mpr gn
    refine ⟨-g,-s,by linarith,sum',?_,negative_coordinate sum' gn'⟩
    intro j
    simp [rows j]

section FiniteRows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A normalized rational feasible point for a finite row system at a fixed threshold. -/
structure Model (R : V → Finset V) (r : ℚ) where
  p : V → ℚ
  value : ℚ
  nonneg : ∀ i, 0≤p i
  normalized : ∑ i, p i = 1
  threshold : r≤value
  rows : ∀ i, value≤∑ j∈R i, p j

namespace Model

variable {R : V → Finset V} {r : ℚ}

def loose (X : Model R r) : Finset V :=
  Finset.univ.filter fun i => X.value < ∑ j∈R i, X.p j

def HasTight (X : Model R r) : Prop := ∃ i, (∑ j∈R i, X.p j) = X.value

private theorem can_tighten [Nonempty V] (X : Model R r) :
    ∃ Y : Model R r, Y.HasTight := by
  classical
  let cost (i : V) := ∑ j∈R i, X.p j
  let S := Finset.univ.image cost
  have hmem (i : V) : cost i∈S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hs : S.Nonempty := ⟨_,hmem (Classical.choice ‹Nonempty V›)⟩
  let z := S.min' hs
  obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (S.min'_mem hs)
  have kmin : cost k=z := eq
  let Y : Model R r := { X with
    value := z
    threshold := X.threshold.trans ((X.rows k).trans_eq kmin)
    rows := fun i => S.min'_le _ (hmem i) }
  exact ⟨Y,k,kmin⟩

private theorem no_short_tight_list (X : Model R r) (ht : X.HasTight)
    (best : ∀ Y : Model R r, Y.HasTight → X.loose.card ≤ Y.loose.card)
    (interior : ∀ Y : Model R r, ∀ i, 0<Y.p i)
    (J : Finset V) [Nonempty J] (few : J.card < Fintype.card V)
    (rep : ∀ i, (∑ k∈R i, X.p k)=X.value → ∃ j : J, R i=R j.val) : False := by
  classical
  obtain ⟨g,s,spos,g0,gs,down⟩ := row_direction (fun j : J => R j.val) (by simpa using few)
  have fix (i : V) (eq : (∑ j∈R i, X.p j)=X.value) : (∑ k∈R i, g k)=s := by
    obtain ⟨j,hj⟩ := rep i eq
    rw [hj]
    exact gs j
  let base : V ⊕ V → ℚ := Sum.elim X.p (fun i => (∑ j∈R i,X.p j)-X.value)
  let slope : V ⊕ V → ℚ := Sum.elim g (fun i => (∑ j∈R i,g j)-s)
  have nonneg (i) : 0≤base i := by
    rcases i with i|i
    · exact X.nonneg i
    · exact sub_nonneg.mpr (X.rows i)
  have flat (i) : base i=0 → slope i=0 := by
    rcases i with i|i
    · exact fun h => ((interior X i).ne' h).elim
    · exact fun h => sub_eq_zero.mpr (fix i (sub_eq_zero.mp h))
  obtain ⟨u,hu⟩ := down
  obtain ⟨t,tpos,region,ι,was,now⟩ := boundary_step base slope nonneg flat ⟨Sum.inl u,hu⟩
  let p' := fun i => X.p i+t*g i
  let val' := X.value+t*s
  have cost (i : V) : (∑ j∈R i,p' j) = (∑ j∈R i,X.p j)+t*(∑ j∈R i,g j) := by
    simp [p',Finset.sum_add_distrib,Finset.mul_sum]
  let Y : Model R r := {
    p := p'
    value := val'
    nonneg := fun i => region (Sum.inl i)
    normalized := by simp [p',Finset.sum_add_distrib,←Finset.mul_sum,g0,X.normalized]
    threshold := by dsimp [val']; exact X.threshold.trans (le_add_of_nonneg_right (mul_nonneg tpos.le spos))
    rows := by
      intro i
      have h := region (Sum.inr i)
      change 0≤((∑ j∈R i,X.p j)-X.value)+t*((∑ j∈R i,g j)-s) at h
      rw [cost]
      dsimp [val']
      linarith
  }
  have holds (i : V) (eq : (∑ j∈R i,X.p j)=X.value) : (∑ j∈R i,Y.p j)=Y.value := by
    change (∑ j∈R i,p' j)=val'
    simp only [cost,eq,fix i eq,val']
  have subset : Y.loose⊆X.loose := by
    intro i hi
    have strict := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! low
    have eq := le_antisymm low (X.rows i)
    exact (holds i eq).not_gt strict
  obtain ⟨a,ha⟩ := ht
  have good := best Y ⟨a,holds a ha⟩
  rcases ι with k|k
  · exact (interior Y k).ne' now
  · have prev : X.value < ∑ j∈R k,X.p j := sub_pos.mp was
    have eq : (∑ j∈R k,Y.p j) = Y.value := by
      change (∑ j∈R k,p' j)=val'
      change (∑ j∈R k,X.p j)-X.value+t*((∑ j∈R k,g j)-s)=0 at now
      rw [cost]
      dsimp [val']
      linarith
    have ss := (Finset.ssubset_iff_of_subset subset).2
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,prev⟩,fun h => eq.not_gt (Finset.mem_filter.mp h).2⟩
    exact (not_lt_of_ge good) (Finset.card_lt_card ss)

/-- A smallest-support row system admits positive rational weights making
every row tight, and cannot have duplicate rows. Here the support hypothesis
only rules out a feasible point on the boundary of the probability simplex. -/
theorem rational_regularization [Nonempty V] (start : Model R r)
    (interior : ∀ Y : Model R r, ∀ i, 0<Y.p i) :
    ∃ X : Model R r, (∀ i, (∑ j∈R i, X.p j)=X.value) ∧ Function.Injective R := by
  classical
  obtain ⟨Y,hY⟩ := can_tighten start
  have ex : ∃ n : ℕ, ∃ X : Model R r, X.HasTight ∧ X.loose.card=n := ⟨_,Y,hY,rfl⟩
  obtain ⟨X,ht,n⟩ := Nat.find_spec ex
  have best (Z : Model R r) (hz : Z.HasTight) : X.loose.card ≤ Z.loose.card :=
    n.trans_le (Nat.find_min' ex ⟨Z,hz,rfl⟩)
  have reg (i : V) : (∑ j∈R i, X.p j)=X.value := by
    by_contra hn
    let J := Finset.univ.filter fun q => (∑ j∈R q,X.p j)=X.value
    obtain ⟨k,hk⟩ := ht
    have inst : Nonempty J := ⟨⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩⟩
    have few : J.card < Fintype.card V := by
      have sub : J ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ J)).2
        ⟨i,Finset.mem_univ _,fun h => hn (Finset.mem_filter.mp h).2⟩
      simpa using Finset.card_lt_card sub
    exact no_short_tight_list X ⟨k,hk⟩ best interior J few (fun q he =>
      ⟨⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩,rfl⟩)
  refine ⟨X,reg,?_⟩
  intro u v eq
  by_contra ne
  let J := Finset.univ.erase u
  have vv : v∈J := Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩
  have inst : Nonempty J := ⟨⟨v,vv⟩⟩
  have few : J.card < Fintype.card V := by
    simpa [J] using Finset.card_erase_lt_of_mem (Finset.mem_univ u)
  apply no_short_tight_list X ht best interior J few
  intro i _
  by_cases same : i=u
  · exact ⟨⟨v,vv⟩,same ▸ eq⟩
  · exact ⟨⟨i,Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩⟩,rfl⟩

end Model
end FiniteRows

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Normalization
