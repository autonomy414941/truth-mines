module

public import TruthMines.Results.EDSAbelianUnits.ChartProduct
public import TruthMines.Results.EDSAbelianUnits.Support
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic.FinCases

/-! A nonconstant Abelian code orbit with a transitive nontrivial
action on names has just one live gap and its inverse. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ChartCycle

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.FibreAction
open TruthMines.Results.EDSAbelianUnits.Support

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V]
variable (M : CoordinateAction G P I V)

def Adj (x y : P) : Prop := x ≠ y ∧ Edge M x y

def diff (x y : P) : I → V := fun i => M.read x i - M.read y i

omit [AddCommGroup V] in
theorem adj_symm {x y : P} (h : Adj M x y) : Adj M y x := by
  obtain ⟨hne,i,hi⟩ := h
  exact ⟨hne.symm,i,fun _ hj => (hi _ hj).symm⟩

theorem adj_has_support (hRead : Function.Injective M.read) {x y : P} (h : Adj M x y) :
    ∃ i, At (diff M x y) i := by
  classical
  obtain ⟨hne,i,hi⟩ := h
  refine ⟨i,fun hz => hne (hRead ?_),fun j hj => sub_eq_zero.mpr (hi j hj)⟩
  funext j
  by_cases he : j = i
  · subst j
    exact sub_eq_zero.mp hz
  · exact hi _ he

theorem support_gives_adj {x y : P} {i : I} (h : At (diff M x y) i) : Adj M x y := by
  refine ⟨?_,i,fun j hj => sub_eq_zero.mp (h.2 j hj)⟩
  intro he
  subst y
  exact h.1 (sub_self _)

theorem translate_support (g : G) {x y : P} {i : I} (h : At (diff M x y) i) :
    At (diff M (M.point g x) (M.point g y)) (M.slot g i) := by
  refine ⟨fun hz => h.1 (sub_eq_zero.mpr ((M.same_read g i x y).1 (sub_eq_zero.mp hz))),?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := (M.slot g).surjective j
  exact sub_eq_zero.mpr ((M.same_read g k x y).2
    (sub_eq_zero.mp (h.2 k (fun he => hj (congrArg (M.slot g) he)))))

omit [AddCommGroup V] in
theorem adj_translate (g : G) {x y : P} (h : Adj M x y) :
    Adj M (M.point g x) (M.point g y) := by
  refine ⟨fun he => h.1 ((M.point g).injective he),?_⟩
  obtain ⟨i,hi⟩ := h.2
  refine ⟨M.slot g i,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := (M.slot g).surjective j
  exact (M.same_read g k x y).2 (hi k (fun he => hj (congrArg (M.slot g) he)))

omit [AddCommGroup V] in
theorem point_comm (g h : G) (p : P) :
    M.point g (M.point h p) = M.point h (M.point g p) := by
  change (M.point g * M.point h) p = (M.point h * M.point g) p
  rw [← map_mul,← map_mul,mul_comm g h]

theorem fixes_slot_of_fixes_point
    (hRead : Function.Injective M.read) (hEdge : ∃ x y, Adj M x y)
    (hP : ∀ x y : P, ∃ g, M.point g x = y) (hI : ∀ i j : I, ∃ g, M.slot g i = j)
    {g : G} {p : P} (hg : M.point g p = p) (i : I) : M.slot g i = i := by
  obtain ⟨x,y,hxy⟩ := hEdge
  obtain ⟨j,hj⟩ := adj_has_support M hRead hxy
  have hex := fixes_all_of_abelian M.point mul_comm hP hg x
  have hey := fixes_all_of_abelian M.point mul_comm hP hg y
  have he := translate_support M g hj
  rw [hex,hey] at he
  exact fixes_all_of_abelian M.slot mul_comm hI (at_ne hj he.1) i

theorem live_each_moving
    (hRead : Function.Injective M.read) (hEdge : ∃ x y, Adj M x y)
    (hP : ∀ x y : P, ∃ g, M.point g x = y) (hI : ∀ i j : I, ∃ g, M.slot g i = j)
    (p : P) (hConn : ∀ x, Relation.ReflTransGen (Edge M) p x)
    {a : G} {i : I} (ha : M.slot a i ≠ i) :
    ∃ g, M.slot g i ≠ i ∧ Adj M p (M.point g p) := by
  classical
  by_contra H
  have noMove (g : G) (hg : Adj M p (M.point g p)) : M.slot g i = i :=
    Classical.byContradiction (fun hn => H ⟨g,hn,hg⟩)
  have pathLift (x : P) (hx : Relation.ReflTransGen (Edge M) p x) :
      ∃ g, M.point g p = x ∧ M.slot g i = i := by
    induction hx with
    | refl => exact ⟨1,by simp,by simp⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      by_cases he : x = y
      · exact ⟨k,hk.trans he,hk'⟩
      · obtain ⟨l,hl⟩ := hP x y
        have hlPoint : M.point (l*k) p = y := by
          rw [map_mul]
          change M.point l (M.point k p) = y
          rw [hk,hl]
        have hEq : M.point k (M.point l p) = y := by
          rw [point_comm M k l,hk,hl]
        have hAdj := adj_translate M k⁻¹ (show Adj M x y from ⟨he,hxy⟩)
        rw [← hk, ← hEq, inv_cancel, inv_cancel] at hAdj
        have hlSlot : M.slot l i = i := noMove l hAdj
        refine ⟨l*k,hlPoint,?_⟩
        rw [map_mul]
        change M.slot l (M.slot k i) = i
        rw [hk',hlSlot]
  obtain ⟨g,hg,hg'⟩ := pathLift (M.point a p) (hConn _)
  have hFix : M.point (g⁻¹*a) p = p := by
    rw [map_mul]
    change M.point g⁻¹ (M.point a p) = p
    rw [← hg,inv_cancel]
  have h0 := fixes_slot_of_fixes_point M hRead hEdge hP hI hFix i
  apply ha
  have h1 := congrArg (fun u => M.slot g u) h0
  simpa only [← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul,hg'] using h1

theorem commuting_gaps (a b : G) (p : P) :
    diff M (M.point b (M.point a p)) (M.point b p) - diff M (M.point a p) p =
    diff M (M.point a (M.point b p)) (M.point a p) - diff M (M.point b p) p := by
  rw [point_comm M b a p]
  funext i
  simp only [Pi.sub_apply,diff]
  abel

/-- The neighbors of the base point are exactly the forward and
backward translates by a single group element. -/
theorem two_neighbours (hRead : Function.Injective M.read)
    (hEdge : ∃ x y, Adj M x y) (hMove : ∃ a : G, ∃ i : I, M.slot a i ≠ i)
    (hP : ∀ x y : P, ∃ g, M.point g x = y) (hI : ∀ i j : I, ∃ g, M.slot g i = j)
    (p : P) (hConn : ∀ x, Relation.ReflTransGen (Edge M) p x) :
    ∃ a : G, (∀ i, M.slot a i ≠ i) ∧
      ∀ y, Adj M p y ↔ y = M.point a p ∨ y = M.point a⁻¹ p := by
  obtain ⟨a₀,i₀,h₀⟩ := hMove
  obtain ⟨a,ha,hAdj⟩ := live_each_moving M hRead hEdge hP hI p hConn h₀
  have haAll (i : I) : M.slot a i ≠ i := fun h =>
    ha (fixes_all_of_abelian M.slot mul_comm hI h i₀)
  have haInv : Adj M p (M.point a⁻¹ p) := by
    have h := adj_translate M a⁻¹ (adj_symm M hAdj)
    rwa [inv_cancel] at h
  refine ⟨a,haAll,fun y => ⟨fun hy => ?_,?_⟩⟩
  · obtain ⟨b,rfl⟩ := hP p y
    obtain ⟨i,hi⟩ := adj_has_support M hRead (adj_symm M hAdj)
    obtain ⟨j,hj⟩ := adj_has_support M hRead (adj_symm M hy)
    have hbi := translate_support M b hi
    have haj := translate_support M a hj
    have hComm := commuting_gaps M a b p
    have hb := moves_of_compare hi hj hbi haj (haAll j) hComm
    rcases compare hi hj hbi haj hb (haAll j) hComm with he | he
    · left
      apply hRead
      funext k
      have he' := congrArg (fun z : I → V => z k + M.read p k) he
      simpa only [diff,sub_add_cancel] using he'.symm
    · right
      apply (M.point a).injective
      rw [cancel_inv]
      apply hRead
      funext k
      have he' := congrArg (fun z : I → V => z k + M.read (M.point a p) k) he
      simpa only [diff,Pi.neg_apply,neg_sub,sub_add_cancel] using he'
  · rintro (rfl|rfl)
    · exact hAdj
    · exact haInv

end TruthMines.Results.EDSAbelianUnits.ChartCycle

namespace TruthMines.Results.EDSAbelianUnits.ChartCycle

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.FibreAction
open TruthMines.Results.EDSAbelianUnits.Support
open Function

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V]
variable (M : CoordinateAction G P I V)

omit [AddCommGroup V] in
theorem neighbours_transport (hP : ∀ x y : P, ∃ g, M.point g x = y)
    (p : P) (a : G)
    (hN : ∀ y, Adj M p y ↔ y = M.point a p ∨ y = M.point a⁻¹ p) :
    ∀ x y, Adj M x y ↔ y = M.point a x ∨ y = M.point a⁻¹ x := by
  intro x y
  obtain ⟨g,hg⟩ := hP p x
  subst x
  constructor
  · intro h
    have ht := adj_translate M g⁻¹ h
    rw [inv_cancel] at ht
    rcases (hN _).1 ht with he | he
    · left
      rw [← cancel_inv M.point g y, he, point_comm M g a p]
    · right
      rw [← cancel_inv M.point g y, he, point_comm M g a⁻¹ p]
  · rintro (h|h)
    · rw [h, point_comm M a g p]
      exact adj_translate M g ((hN _).2 (Or.inl rfl))
    · rw [h, point_comm M a⁻¹ g p]
      exact adj_translate M g ((hN _).2 (Or.inr rfl))

omit [AddCommGroup V] in
theorem successor_reaches [Finite P] (p : P) (a : G)
    (hC : ∀ x : P, Relation.ReflTransGen (Edge M) p x)
    (hN : ∀ x y, Adj M x y ↔ y = M.point a x ∨ y = M.point a⁻¹ x) :
    ∀ x y : P, ∃ n : ℕ, (M.point a)^[n] x = y := by
  classical
  have half (y : P) : (M.point a).SameCycle p y := by
    have path := hC y
    induction path with
    | refl => exact Equiv.Perm.SameCycle.refl _ _
    | @tail x y _ he ih =>
      by_cases heq : x = y
      · simpa only [heq] using ih
      · rcases (hN x y).1 ⟨heq,he⟩ with h | h
        · exact ih.trans ⟨1,by simpa using h.symm⟩
        · exact ih.trans ⟨-1,by simpa [map_inv] using h.symm⟩
  intro x y
  obtain ⟨n,hn⟩ := ((half x).symm.trans (half y)).exists_nat_pow_eq
  exact ⟨n,by simpa only [Equiv.Perm.coe_pow] using hn⟩

theorem diff_reverse (x y : P) : diff M y x = -diff M x y := by
  funext i
  simp [diff,neg_sub]

theorem support_reverse {x y : P} {i : I} (h : At (diff M x y) i) : At (diff M y x) i := by
  rw [diff_reverse]
  exact ⟨neg_ne_zero.mpr h.1,fun j hj => by simp [h.2 j hj]⟩

theorem no_two_step (hRead : Function.Injective M.read) (a : G)
    (ha : ∀ i, M.slot a i ≠ i) {p : P} (hAdj : Adj M p (M.point a p)) :
    M.point a (M.point a p) ≠ p := by
  intro h
  obtain ⟨i,hi⟩ := adj_has_support M hRead (adj_symm M hAdj)
  have he := translate_support M a hi
  rw [h] at he
  exact ha i (at_ne (support_reverse M hi) he.1)

theorem no_three_step (hRead : Function.Injective M.read) (a : G)
    (ha : ∀ i, M.slot a i ≠ i) {p : P}
    (hN : ∀ x y, Adj M x y ↔ y = M.point a x ∨ y = M.point a⁻¹ x) :
    M.point a (M.point a (M.point a p)) ≠ p := by
  intro h₃
  have ha₁ := (hN p _).2 (Or.inl rfl)
  have ha₂ : M.point a (M.point a p) = M.point a⁻¹ p := by
    apply (M.point a).injective
    rw [h₃,cancel_inv]
  have ha₃ := (hN p _).2 (Or.inr ha₂)
  obtain ⟨i,hi⟩ := adj_has_support M hRead (adj_symm M ha₁)
  obtain ⟨k,hk⟩ := adj_has_support M hRead (adj_symm M ha₃)
  have he := translate_support M a hi
  let j := M.slot a i
  have hd : diff M (M.point a (M.point a p)) p =
      diff M (M.point a (M.point a p)) (M.point a p) + diff M (M.point a p) p := by
    funext r
    simp only [diff,Pi.add_apply]
    abel
  have hki : i = k := at_ne hk (by
    rw [hd,Pi.add_apply,he.2 i (ha i).symm,zero_add]
    exact hi.1)
  have hkj : j = k := at_ne hk (by
    rw [hd,Pi.add_apply,hi.2 j (ha i),add_zero]
    exact he.1)
  exact ha i (hkj.trans hki.symm)

theorem card_four [Fintype P] (hRead : Function.Injective M.read) (a : G)
    (ha : ∀ i, M.slot a i ≠ i) (p : P)
    (hN : ∀ x y, Adj M x y ↔ y = M.point a x ∨ y = M.point a⁻¹ x) :
    4 ≤ Fintype.card P := by
  let f := M.point a
  have hAdj : Adj M p (f p) := (hN p _).2 (Or.inl rfl)
  have h1 : f p ≠ p := hAdj.1.symm
  have h2 : f (f p) ≠ p := no_two_step M hRead a ha hAdj
  have h3 : f (f (f p)) ≠ p := no_three_step M hRead a ha hN
  have h12 : f (f p) ≠ f p := fun he => h1 (f.injective he)
  have h13 : f (f (f p)) ≠ f p := fun he => h2 (f.injective he)
  have h23 : f (f (f p)) ≠ f (f p) := fun he => h12 (f.injective he)
  classical
  let S : Finset P := {p, f p, f (f p), f (f (f p))}
  have hMem0 : p ∉ ({f p, f (f p), f (f (f p))} : Finset P) := by
    simp [Ne.symm h1,Ne.symm h2,Ne.symm h3]
  have hMem1 : f p ∉ ({f (f p), f (f (f p))} : Finset P) := by
    simp [Ne.symm h12,Ne.symm h13]
  have hMem2 : f (f p) ∉ ({f (f (f p))} : Finset P) := by
    simp [Ne.symm h23]
  have hc : S.card = 4 := by
    unfold S
    rw [Finset.card_insert_of_notMem hMem0,Finset.card_insert_of_notMem hMem1,
      Finset.card_insert_of_notMem hMem2,Finset.card_singleton]
  rw [← hc]
  exact Finset.card_le_univ S

end TruthMines.Results.EDSAbelianUnits.ChartCycle
