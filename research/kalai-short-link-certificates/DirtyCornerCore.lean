import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DirtyCorner
open scoped BigOperators

def mark (b : Bool) : ZMod 2 := if b then 1 else 0

def samePair (p : Equiv.Perm (Fin 3)) (a b : Fin 3) : Bool :=
  (p a == a || p a == b) && (p b == a || p b == b)

def internalMove (p : Equiv.Perm (Fin 3)) (a b : Fin 3) : Bool :=
  (p a == b) || (p b == a)

set_option maxRecDepth 10000 in
theorem nonpartner_step :
    ∀ (p : Equiv.Perm (Fin 3)) (a b k : Fin 3),
      a ≠ b → internalMove p a b = false →
      mark (p k != k) =
        mark (k == a) + mark (k == b) + mark (k == p a) + mark (k == p b) := by
  decide

set_option maxRecDepth 10000 in
theorem stable_step :
    ∀ (p : Equiv.Perm (Fin 3)) (a b k : Fin 3),
      a ≠ b → samePair p a b = true →
      mark (p k != k) = mark (k == a) + mark (k == p a) := by
  decide

end DirtyCorner

namespace DirtyCorner
open scoped BigOperators

/-- A common dual graph with the two orders on each triangular ridge.
The old and new edge-link telescope and the old mod-two homology step
are stated explicitly below rather than hidden in this incidence data. -/
structure Setup (V W T R : Type*) where
  left : R → T
  right : R → T
  old : R → Fin 3 → V
  new : R → Fin 3 → W
  perm : R → Equiv.Perm (Fin 3)
  label : T → V → W
  old_inj : ∀ r, Function.Injective (old r)
  new_inj : ∀ r, Function.Injective (new r)
  left_label : ∀ r i, label (left r) (old r i) = new r i
  right_label : ∀ r i, label (right r) (old r i) = new r (perm r i)

namespace Setup

variable {V W T R : Type*} [DecidableEq V] [DecidableEq W] [Fintype R]
variable (S : Setup V W T R)

def oldFace (r : R) : Finset V := Finset.univ.image (S.old r)

def newFace (r : R) : Finset W := Finset.univ.image (S.new r)

def oldAround (a b : V) : Finset R :=
  Finset.univ.filter fun r => a ∈ S.oldFace r ∧ b ∈ S.oldFace r

def newAround (a b : W) : Finset R :=
  Finset.univ.filter fun r => a ∈ S.newFace r ∧ b ∈ S.newFace r

def moves (w : W) (r : R) : Prop :=
  ∃ k : Fin 3, S.new r k = w ∧ S.perm r k ≠ k

noncomputable def moveChain (w : W) (r : R) : ZMod 2 := by
  classical
  exact if S.moves w r then 1 else 0

def partner (a b : V) : Prop :=
  ∃ r i j, S.old r i = a ∧ S.old r j = b ∧ internalMove (S.perm r) i j = true

def stable (a b : V) : Prop :=
  ∀ r i j, S.old r i = a → S.old r j = b → samePair (S.perm r) i j = true

def dirty (a b : V) : Prop := S.partner a b ∧ ¬ S.stable a b

def flag (w : W) (a : V) (t : T) : ZMod 2 := mark (w == S.label t a)

def pairFlag (w : W) (a b : V) (t : T) : ZMod 2 := S.flag w a t + S.flag w b t

omit [DecidableEq V] [Fintype R] in
theorem flag_left {r : R} {k : Fin 3} (i : Fin 3) :
    S.flag (S.new r k) (S.old r i) (S.left r) = mark (k == i) := by
  unfold flag
  rw [S.left_label]
  by_cases h : k = i
  · simp [h]
  · have hn : S.new r k ≠ S.new r i := fun he => h (S.new_inj r he)
    simp [mark,beq_iff_eq,h,hn]

omit [DecidableEq V] [Fintype R] in
theorem flag_right {r : R} {k : Fin 3} (i : Fin 3) :
    S.flag (S.new r k) (S.old r i) (S.right r) = mark (k == S.perm r i) := by
  unfold flag
  rw [S.right_label]
  by_cases h : k = S.perm r i
  · simp [h]
  · have hn : S.new r k ≠ S.new r (S.perm r i) := fun he => h (S.new_inj r he)
    simp [mark,beq_iff_eq,h,hn]

omit [DecidableEq V] [DecidableEq W] [Fintype R] in
theorem chain_eq_mark (r : R) (k : Fin 3) :
    S.moveChain (S.new r k) r = mark (S.perm r k != k) := by
  classical
  have hh : S.moves (S.new r k) r ↔ S.perm r k ≠ k := by
    constructor
    · rintro ⟨i, hi, hm⟩
      have he : i = k := S.new_inj r hi
      simpa [he] using hm
    · intro h
      exact ⟨k,rfl,h⟩
  by_cases h : S.perm r k = k
  · simp [moveChain,hh,mark,h]
  · simp [moveChain,hh,mark,h]

omit [DecidableEq V] [DecidableEq W] [Fintype R] in
theorem chain_eq_zero_of_absent {w : W} {r : R} (h : ∀ k, S.new r k ≠ w) :
    S.moveChain w r = 0 := by
  classical
  have h' : ¬ S.moves w r := fun ⟨i,he,_⟩ => h i he
  simp [moveChain,h']

theorem nonpartner_ridge {a b : V} {r : R} (h : a ≠ b)
    (hr : r ∈ S.oldAround a b) (hn : ¬ S.partner a b) (w : W) :
    S.moveChain w r = S.pairFlag w a b (S.left r) + S.pairFlag w a b (S.right r) := by
  classical
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  have hij : i ≠ j := by
    intro e
    exact h (hi.symm.trans (e ▸ hj))
  have hw' : internalMove (S.perm r) i j = false := by
    cases he : internalMove (S.perm r) i j
    · rfl
    · exact False.elim (hn ⟨r,i,j,hi,hj,he⟩)
  by_cases hw : ∃ k, S.new r k = w
  · obtain ⟨k,rfl⟩ := hw
    subst a
    subst b
    rw [chain_eq_mark]
    simp only [pairFlag, flag_left, flag_right]
    simpa [add_assoc] using nonpartner_step (S.perm r) i j k hij hw'
  · rw [chain_eq_zero_of_absent S (fun k he => hw ⟨k,he⟩)]
    subst a
    subst b
    have hwN (k : Fin 3) : w ≠ S.new r k := fun he => hw ⟨k,he.symm⟩
    simp [pairFlag,flag,mark,S.left_label,S.right_label,hwN]

theorem stable_ridge {a b : V} {r : R} (h : a ≠ b)
    (hr : r ∈ S.oldAround a b) (hs : S.stable a b) (w : W) :
    S.moveChain w r = S.flag w a (S.left r) + S.flag w a (S.right r) := by
  classical
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  have hij : i ≠ j := by
    intro e
    exact h (hi.symm.trans (e ▸ hj))
  have hp := hs r i j hi hj
  by_cases hw : ∃ k, S.new r k = w
  · obtain ⟨k,rfl⟩ := hw
    subst a
    rw [chain_eq_mark,flag_left,flag_right]
    exact stable_step (S.perm r) i j k hij hp
  · rw [chain_eq_zero_of_absent S (fun k he => hw ⟨k,he⟩)]
    subst a
    have hwN (k : Fin 3) : w ≠ S.new r k := fun he => hw ⟨k,he.symm⟩
    simp [flag,mark,S.left_label,S.right_label,hwN]


/-- Verified by the two appearances of each tetrahedron in an edge link. -/
def OldTelescope : Prop :=
  ∀ a b : V, a ≠ b → ∀ f : T → ZMod 2,
    (∑ r ∈ S.oldAround a b, (f (S.left r) + f (S.right r))) = 0

def NewTelescope : Prop :=
  ∀ a b : W, a ≠ b → ∀ f : T → ZMod 2,
    (∑ r ∈ S.newAround a b, (f (S.left r) + f (S.right r))) = 0

def OldClosed (D : R → ZMod 2) : Prop :=
  ∀ a b : V, a ≠ b → (∑ r ∈ S.oldAround a b, D r) = 0

/-- The vanishing H_2 hypothesis, stated as exactness of triangle chains. -/
def OldExact : Prop :=
  ∀ D : R → ZMod 2, S.OldClosed D →
    ∃ f : T → ZMod 2, ∀ r : R, D r = f (S.left r) + f (S.right r)

theorem boundary_zero_outside_dirty
    (hold : S.OldTelescope) (w : W) {a b : V} (hab : a ≠ b) (hn : ¬ S.dirty a b) :
    (∑ r ∈ S.oldAround a b, S.moveChain w r) = 0 := by
  classical
  by_cases hp : S.partner a b
  · have hs : S.stable a b := by
      by_contra ht
      exact hn ⟨hp,ht⟩
    calc
      _ = ∑ r ∈ S.oldAround a b, (S.flag w a (S.left r) + S.flag w a (S.right r)) := by
        exact Finset.sum_congr rfl (fun r hr => S.stable_ridge hab hr hs w)
      _ = 0 := hold a b hab (S.flag w a)
  · calc
      _ = ∑ r ∈ S.oldAround a b, (S.pairFlag w a b (S.left r) + S.pairFlag w a b (S.right r)) := by
        exact Finset.sum_congr rfl (fun r hr => S.nonpartner_ridge hab hr hp w)
      _ = 0 := hold a b hab (S.pairFlag w a b)

theorem complement_pair :
    ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

theorem distinct_cover :
    ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide

omit [DecidableEq V] [Fintype R] in
theorem newFace_card (r : R) : (S.newFace r).card = 3 := by
  unfold newFace
  rw [Finset.card_image_of_injective _ (S.new_inj r)]
  decide

theorem new_boundary_one (hface : Function.Injective S.newFace)
    {w : W} {r₀ : R} (hmove : S.moves w r₀) :
    ∃ a b : W, a ≠ b ∧ (∑ r ∈ S.newAround a b, S.moveChain w r) = 1 := by
  classical
  obtain ⟨k,hk,hm⟩ := hmove
  obtain ⟨i,j,hij,hik,hjk⟩ := complement_pair k
  let a := S.new r₀ i
  let b := S.new r₀ j
  have hab : a ≠ b := fun h => hij (S.new_inj r₀ h)
  have ha : a ∈ S.newFace r₀ := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hb : b ∈ S.newFace r₀ := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have h₀ : r₀ ∈ S.newAround a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩
  have eq₀ (r : R) (hr : r ∈ S.newAround a b) (hm : S.moves w r) : r = r₀ := by
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨l,hl,_⟩ := hm
    have hw : w ∈ S.newFace r := Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩
    have hin : S.newFace r₀ ⊆ S.newFace r := by
      intro v hv
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
      rcases distinct_cover i j k q hij hik hjk with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · rwa [hk]
    have he : S.newFace r₀ = S.newFace r := by
      apply Finset.eq_of_subset_of_card_le hin
      rw [S.newFace_card, S.newFace_card]
    exact (hface he).symm
  refine ⟨a,b,hab,?_⟩
  rw [Finset.sum_eq_single r₀]
  · have hh : S.moves w r₀ := ⟨k,hk,hm⟩
    simp [moveChain,hh]
  · intro r hr hn
    have hx : ¬ S.moves w r := fun hm => hn (eq₀ r hr hm)
    simp [moveChain,hx]
  · intro contradiction
    exact (contradiction h₀).elim

/-- Every moved target vertex has nonzero old boundary supported on dirty pairs. -/
theorem exists_dirty_boundary
    (hold : S.OldTelescope) (hnew : S.NewTelescope)
    (hexact : S.OldExact) (hface : Function.Injective S.newFace)
    {w : W} {r₀ : R} (hmove : S.moves w r₀) :
    ∃ a b : V, a ≠ b ∧ S.dirty a b ∧ (∑ r ∈ S.oldAround a b, S.moveChain w r) ≠ 0 := by
  classical
  by_contra hn
  have hc : S.OldClosed (S.moveChain w) := by
    intro a b hab
    by_cases hd : S.dirty a b
    · by_contra h
      exact hn ⟨a,b,hab,hd,h⟩
    · exact S.boundary_zero_outside_dirty hold w hab hd
  obtain ⟨f,hf⟩ := hexact _ hc
  obtain ⟨a,b,hab,h⟩ := S.new_boundary_one hface hmove
  have hsum : (∑ r ∈ S.newAround a b, S.moveChain w r) = 0 := by
    rw [Finset.sum_congr rfl (fun r _ => hf r)]
    exact hnew a b hab f
  have he : (1 : ZMod 2) = 0 := h.symm.trans hsum
  exact one_ne_zero he

theorem unique_of_stable
    (hold : S.OldTelescope) (hnew : S.NewTelescope)
    (hexact : S.OldExact) (hface : Function.Injective S.newFace)
    (hs : ∀ a b, a ≠ b → S.partner a b → S.stable a b) :
    ∀ r, S.perm r = Equiv.refl _ := by
  intro r
  apply Equiv.ext
  intro k
  change S.perm r k = k
  by_contra hn
  have hm : S.moves (S.new r k) r := ⟨k,rfl,hn⟩
  obtain ⟨a,b,hab,hd,_⟩ := S.exists_dirty_boundary hold hnew hexact hface hm
  exact hd.2 (hs a b hab hd.1)


omit [DecidableEq V] [DecidableEq W] [Fintype R] in
theorem fixed_pair_partner
    : ∀ (p : Equiv.Perm (Fin 3)) (i j a b : Fin 3),
        i ≠ j → a ≠ b → samePair p i j = true → internalMove p a b = true →
        (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  decide

omit [DecidableEq V] [DecidableEq W] [Fintype R] in
theorem samePair_comm (p : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    samePair p a b = samePair p b a := by
  simp [samePair, Bool.and_comm, Bool.or_comm]

omit [DecidableEq V] [DecidableEq W] [Fintype R] in
theorem stable_symm {a b : V} (h : S.stable a b) : S.stable b a := by
  intro r i j hi hj
  rw [samePair_comm]
  exact h r j i hj hi

/-- When each triangle contains a pair stable at every incident triangle,
there are no changes. Short edge links supply such stable pairs. -/
theorem unique_of_stable_cover
    (hold : S.OldTelescope) (hnew : S.NewTelescope)
    (hexact : S.OldExact) (hface : Function.Injective S.newFace)
    (hcover : ∀ r, ∃ i j : Fin 3, i ≠ j ∧ S.stable (S.old r i) (S.old r j)) :
    ∀ r, S.perm r = Equiv.refl _ := by
  apply S.unique_of_stable hold hnew hexact hface
  intro a b hab hp
  obtain ⟨r,i,j,hi,hj,hm⟩ := hp
  obtain ⟨x,y,hxy,hs⟩ := hcover r
  have hij : i ≠ j := by
    intro h
    exact hab (hi.symm.trans ((congrArg (S.old r) h).trans hj))
  have ht := hs r x y rfl rfl
  rcases fixed_pair_partner (S.perm r) x y i j hxy hij ht hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [hi,hj] using hs
  · simpa [hi,hj] using S.stable_symm hs

end Setup

/-- A finite incidence telescope when every vertex appears with even degree. -/
theorem sum_link_telescope {F R : Type*} [Fintype F] [DecidableEq F]
    (A : Finset R) (l r : R → F)
    (hEnds : ∀ e ∈ A, l e ≠ r e)
    (hEven : ∀ v : F, ((A.filter fun e => v = l e ∨ v = r e).card : ZMod 2) = 0)
    (f : F → ZMod 2) :
    (∑ e ∈ A, (f (l e) + f (r e))) = 0 := by
  classical
  have hpair (e : R) (he : e ∈ A) :
      (∑ v : F, if v = l e ∨ v = r e then f v else 0) = f (l e) + f (r e) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun v : F => v = l e ∨ v = r e) = {l e, r e} := by
      ext v
      simp
    rw [hfilter]
    simp [hEnds e he]
  calc
    _ = ∑ e ∈ A, ∑ v : F, if v = l e ∨ v = r e then f v else 0 := by
      exact Finset.sum_congr rfl (fun e he => (hpair e he).symm)
    _ = ∑ v : F, ∑ e ∈ A, if v = l e ∨ v = r e then f v else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hEven v, zero_mul]

#print axioms Setup.unique_of_stable_cover
#print axioms sum_link_telescope

end DirtyCorner
