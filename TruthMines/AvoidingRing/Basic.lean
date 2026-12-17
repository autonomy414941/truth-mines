import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-!
# The ring-defect model for one-state avoidance

The target is `none`; the other states form a cyclic ring.
The two letters are a defect map and rotation by one.
-/

namespace TruthMines.AvoidingRing

variable {m : ℕ} [NeZero m]

def rotate : Option (ZMod m) → Option (ZMod m)
  | none => none
  | some z => some (z + 1)

def run (a : Option (ZMod m) → Option (ZMod m)) :
    List Bool → Option (ZMod m) → Option (ZMod m)
  | [], s => s
  | false :: w, s => run a w (a s)
  | true :: w, s => run a w (rotate s)

def Missing (a : Option (ZMod m) → Option (ZMod m))
    (w : List Bool) (s : Option (ZMod m)) : Prop :=
  ∀ x, run a w x ≠ s

theorem run_append (a : Option (ZMod m) → Option (ZMod m))
    (w v : List Bool) (s : Option (ZMod m)) :
    run a (w ++ v) s = run a v (run a w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => cases b <;> simp [run, ih]

theorem run_rotation (a : Option (ZMod m) → Option (ZMod m))
    (k : ℕ) (s : Option (ZMod m)) :
    run a (List.replicate k true) s = s.map (· + (k : ZMod m)) := by
  induction k generalizing s with
  | zero => cases s <;> simp [run]
  | succ k ih =>
    cases s with
    | none => simp [List.replicate_succ, run, ih, rotate]
    | some z =>
      simp [List.replicate_succ, run, ih, rotate, Nat.cast_succ, add_assoc,
        add_comm, add_left_comm]

def turns (z : ZMod m) : List Bool :=
  List.replicate z.val true

theorem missing_turns (a : Option (ZMod m) → Option (ZMod m))
    {w : List Bool} {s : ZMod m} (h : Missing a w (some s)) (z : ZMod m) :
    Missing a (w ++ turns z) (some (s + z)) := by
  intro x hx
  rw [run_append, turns, run_rotation, ZMod.natCast_zmod_val] at hx
  cases e : run a w x with
  | none => simp [e] at hx
  | some y =>
    have yy : y = s := by simpa [e] using hx
    exact h x (e.trans (congrArg Option.some yy))

theorem missing_defect (a : Option (ZMod m) → Option (ZMod m))
    {w : List Bool} {x y : Option (ZMod m)}
    (h : Missing a w x) (hf : ∀ v, a v = y → v = x) :
    Missing a (w ++ [false]) y := by
  intro v hv
  rw [run_append] at hv
  exact h v (hf _ hv)

theorem missing_target_of_pair (a : Option (ZMod m) → Option (ZMod m))
    {w : List Bool} {u v : ZMod m}
    (hu : Missing a w (some u)) (hv : Missing a w (some v))
    (hf : ∀ s, a s = none → s = some u ∨ s = some v) :
    Missing a (w ++ [false]) none := by
  intro x hx
  rw [run_append] at hx
  rcases hf _ hx with h | h
  · exact hu x h
  · exact hv x h

/-- Three defect letters suffice when a non-target source can make the
correct cyclic gap. The two rotation lengths cannot both be maximal. -/
theorem three_defects
    (a : Option (ZMod m) → Option (ZMod m)) (s p d : ZMod m)
    (h0 : ∀ x, a x ≠ some 0)
    (hs : ∀ x, a x = some d → x = some s)
    (hp : a (some p) = none)
    (hf : ∀ x, a x = none → x = some p ∨ x = some (d + p))
    (hd : a (some s) = some d) :
    ∃ w, w.length ≤ 2 * m ∧ Missing a w none := by
  have h0' : Missing a [false] (some 0) := fun x => h0 x
  have hstep := missing_turns a h0' s
  have hd' := missing_defect a (by simpa using hstep) hs
  have hz : Missing a (([false] ++ turns s) ++ [false]) (some 0) := by
    intro x hx
    rw [run_append] at hx
    exact h0 _ hx
  have h1 := missing_turns a hz p
  have h2 := missing_turns a hd' p
  have hneq : s ≠ p := by
    intro h
    rw [h, hp] at hd
    cases hd
  have hslt := ZMod.val_lt s
  have hplt := ZMod.val_lt p
  have hval : s.val ≠ p.val := by
    intro h
    apply hneq
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k : ZMod m)) h
  refine ⟨((([false] ++ turns s) ++ [false]) ++ turns p) ++ [false], ?_, ?_⟩
  · simp [turns]
    omega
  · exact missing_target_of_pair a (by simpa using h1) h2 hf


/-- A fourth defect letter suffices when the two holes created by the second
defect can be transported to predecessors of the final forbidden pair. -/
theorem four_defects
    (a : Option (ZMod m) → Option (ZMod m)) (s u d x y t : ZMod m)
    (h0 : ∀ v, a v ≠ some 0)
    (hs : ∀ v, a v = some d → v = some s)
    (hx : ∀ v, a v = some x → v = some u)
    (hy : ∀ v, a v = some y → v = some (d + u))
    (hf : ∀ v, a v = none → v = some (x + t) ∨ v = some (y + t))
    (htime : 4 + s.val + u.val + t.val ≤ 2 * m) :
    ∃ w, w.length ≤ 2 * m ∧ Missing a w none := by
  have h0' : Missing a [false] (some 0) := fun v => h0 v
  have hstep := missing_turns a h0' s
  have hd := missing_defect a (by simpa using hstep) hs
  have hz : Missing a (([false] ++ turns s) ++ [false]) (some 0) := by
    intro v hv
    rw [run_append] at hv
    exact h0 _ hv
  have h1 := missing_turns a hz u
  have h2 := missing_turns a hd u
  have h3 := missing_defect a (by simpa using h1) hx
  have h4 := missing_defect a h2 hy
  have h5 := missing_turns a h3 t
  have h6 := missing_turns a h4 t
  refine ⟨_, ?_, missing_target_of_pair a h5 (by simpa [List.append_assoc] using h6) hf⟩
  simp [turns]
  omega

/-- A rank-defect map that preserves the antipodal relation on its
injective part cannot create an antipodal hole pair from a lone hole. -/
theorem target_not_avoidable_of_antipodal
    (h : ZMod m) (a : Option (ZMod m) → Option (ZMod m)) (p : ZMod m)
    (h0 : ∀ s, a s ≠ some 0)
    (ht : a none = some h)
    (hpre : ∀ s, a s = none ↔ s = some p ∨ s = some (p + h))
    (hex : ∀ x ≠ 0, x ≠ h → ∃ s, a (some s) = some x)
    (hsym : h + h = 0) (hn : h ≠ 0)
    (hcompat : ∀ u v x y : ZMod m, a (some u) = some x →
      a (some v) = some y → y = x + h → v = u + h) :
    ∀ w, ¬ Missing a w none := by
  intro w
  have inv : ∀ v : List Bool, (¬ Missing a v none) ∧
      ∀ z : ZMod m, Missing a v (some z) → ¬ Missing a v (some (z + h)) := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      constructor
      · intro hv
        exact hv none rfl
      · intro z hz
        exact False.elim (hz (some z) rfl)
    | append_singleton v b ih =>
      cases b with
      | true =>
        constructor
        · intro hv
          obtain ⟨x,hx⟩ := not_forall.mp ih.1
          exact hv x (by simp [run_append,run,not_not.mp hx,rotate])
        · intro z hz hz'
          have lift (t : ZMod m) (hh : Missing a (v ++ [true]) (some t)) :
              Missing a v (some (t - 1)) := by
            intro x hx
            apply hh x
            simp [run_append,run,hx,rotate]
          apply ih.2 (z - 1) (lift z hz)
          have e : z + h - 1 = z - 1 + h := by simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
          simpa only [e] using lift (z + h) hz'
      | false =>
        constructor
        · intro hv
          have miss (t : Option (ZMod m)) (ht' : a t = none) :
              Missing a v t := by
            intro x hx
            exact hv x (by simpa [run_append,run,hx] using ht')
          exact ih.2 p (miss _ ((hpre _).2 (.inl rfl))) (miss _ ((hpre _).2 (.inr rfl)))
        · intro z hz hy
          have miss (t : Option (ZMod m)) (u : ZMod m)
              (hu : a t = some u) (hu' : Missing a (v ++ [false]) (some u)) :
              Missing a v t := by
            intro x hx
            exact hu' x (by simpa [run_append,run,hx] using hu)
          by_cases e : z = 0
          · subst z
            exact ih.1 (miss none h ht (by simpa using hy))
          by_cases e' : z = h
          · subst z
            exact ih.1 (miss none h ht hz)
          have en : z + h ≠ 0 := by
            intro hh
            apply e'
            calc
              z = (z + h) + h := by simp [add_assoc,hsym]
              _ = h := by simp [hh]
          have en' : z + h ≠ h := by
            intro hh
            exact e (by simpa using congrArg (· - h) hh)
          obtain ⟨u,hu⟩ := hex z e e'
          obtain ⟨t,ht'⟩ := hex (z + h) en en'
          have e'' := hcompat u t z (z + h) hu ht' rfl
          apply ih.2 u (miss _ z hu hz)
          simpa [e''] using miss _ (z + h) ht' hy
  exact (inv w).1


/-- A collision-free coordinate of a ring output can be used to create
the required second hole unless both orientations use the target itself. -/
theorem avoid_of_nonexceptional
    (a : Option (ZMod m) → Option (ZMod m)) (p q : ZMod m)
    (hn : p ≠ q)
    (h0 : ∀ s, a s ≠ some 0)
    (hpre : ∀ s, a s = none ↔ s = some p ∨ s = some q)
    (hinj : ∀ s t d, a s = some d → a t = some d → s = t)
    (hex : ∀ d : ZMod m, d ≠ 0 → ∃ s, a s = some d)
    (hcase : a none ≠ some (q - p) ∨ a none ≠ some (p - q)) :
    ∃ w, w.length ≤ 2 * m ∧ Missing a w none := by
  have generic (p q : ZMod m) (hn : p ≠ q)
      (hpq : ∀ s, a s = none ↔ s = some p ∨ s = some q)
      (hh : a none ≠ some (q - p)) :
      ∃ w, w.length ≤ 2 * m ∧ Missing a w none := by
    obtain ⟨s,hs⟩ := hex (q - p) (sub_ne_zero.mpr hn.symm)
    cases s with
    | none => exact False.elim (hh hs)
    | some s =>
      apply three_defects a s p (q - p) h0 (fun v hv => hinj _ _ _ hv hs)
        ((hpq _).2 (.inl rfl)) (fun x hx => ?_) hs
      simpa using (hpq _).1 hx
  rcases hcase with h | h
  · exact generic p q hn hpre h
  · exact generic q p hn.symm (fun s => (hpre s).trans or_comm) h


section Even

variable (h : ℕ) [NeZero (2*h)]

def midpoint : ZMod (2*h) := (h : ℕ)

lemma midpoint_val : (midpoint h).val = h := by
  unfold midpoint
  apply ZMod.val_natCast_of_lt
  have hh : 2*h ≠ 0 := NeZero.ne _
  omega

lemma midpoint_twice : midpoint h + midpoint h = 0 := by
  unfold midpoint
  rw [← Nat.cast_add, show h+h = 2*h by omega]
  exact ZMod.natCast_self (2*h)

lemma midpoint_ne_zero : midpoint h ≠ 0 := by
  intro e
  have h0 := (ZMod.val_eq_zero _).2 e
  rw [midpoint_val] at h0
  exact (NeZero.ne (2*h)) (by omega)

lemma add_midpoint_val (z : ZMod (2*h)) :
    (z + midpoint h).val = if z.val < h then z.val+h else z.val-h := by
  rw [ZMod.val_add, midpoint_val]
  have hz := ZMod.val_lt z
  split
  · rename_i hh
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i hh
    have e : z.val+h = (z.val-h)+2*h := by omega
    rw [e, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

lemma exists_low (z : ZMod (2*h)) :
    ∃ t, t.val < h ∧ (t = z ∨ t = z + midpoint h) := by
  by_cases hz : z.val < h
  · exact ⟨z,hz,.inl rfl⟩
  · refine ⟨z + midpoint h, ?_, .inr rfl⟩
    rw [add_midpoint_val, if_neg hz]
    have ht := ZMod.val_lt z
    omega

theorem avoid_exceptional (a : Option (ZMod (2*h)) → Option (ZMod (2*h)))
    (p : ZMod (2*h)) (h0 : ∀ s, a s ≠ some 0)
    (ht : a none = some (midpoint h))
    (hpre : ∀ s, a s = none ↔ s = some p ∨ s = some (p + midpoint h))
    (hinj : ∀ s t z, a s = some z → a t = some z → s = t)
    (hex : ∀ z, z ≠ 0 → z ≠ midpoint h → ∃ s, a (some s) = some z)
    (hav : ∃ w, Missing a w none) :
    ∃ w, w.length ≤ 2 * (2*h) ∧ Missing a w none := by
  let H := midpoint h
  have hH : H+H = 0 := midpoint_twice h
  have hN : H ≠ 0 := midpoint_ne_zero h
  let Broken (u v : ZMod (2*h)) : Prop :=
    ∃ x, a (some u) = some x ∧ a (some v) = some (x+H) ∧ v ≠ u+H
  have symm {u v} (e : Broken u v) : Broken v u := by
    obtain ⟨x,hx,hy,hv⟩ := e
    refine ⟨x+H,hy, ?_, ?_⟩
    · simpa [add_assoc,hH] using hx
    · intro e
      apply hv
      rw [e, add_assoc,hH,add_zero]
  have broken : ∃ u v, Broken u v := by
    by_contra! hn
    obtain ⟨w,hw⟩ := hav
    apply target_not_avoidable_of_antipodal H a p h0 ht hpre hex hH hN _ w hw
    intro u v x y hx hy he
    apply Classical.byContradiction
    intro e
    exact hn u v ⟨x,hx,he ▸ hy,e⟩
  have partner {u v} (e : Broken u v) : ∃ z, Broken (u+H) z := by
    obtain ⟨x,hx,hy,hv⟩ := e
    have hup : u ≠ p := by
      intro hh
      have ee := (hpre (some u)).2 (.inl (congrArg Option.some hh))
      rw [hx] at ee
      cases ee
    have hup' : u ≠ p+H := by
      intro hh
      have ee := (hpre (some u)).2 (.inr (congrArg Option.some hh))
      rw [hx] at ee
      cases ee
    have hh' : a (some (u+H)) ≠ none := by
      intro e
      rcases (hpre _).1 e with j | j
      · apply hup'
        have jj : u+H=p := Option.some.inj j
        calc
          u = (u+H)+H := by simp [add_assoc,hH]
          _ = p+H := by rw [jj]
      · exact hup (add_right_cancel (Option.some.inj j))
    cases eu : a (some (u+H)) with
    | none => exact False.elim (hh' eu)
    | some y =>
      have hy0 : y ≠ 0 := by intro j; exact h0 _ (j ▸ eu)
      have hyH : y ≠ H := by
        intro j
        have j' : some (u+H) = none := hinj _ _ _ eu (by simpa [j,H] using ht)
        cases j'
      have hy' : y+H ≠ 0 := by
        intro j
        apply hyH
        calc
          y = (y+H)+H := by simp [add_assoc,hH]
          _ = H := by simp [j]
      have hy'' : y+H ≠ H := fun j => hy0 (by simpa using congrArg (·-H) j)
      obtain ⟨z,hz⟩ := hex (y+H) hy' hy''
      refine ⟨z,y,eu,hz, ?_⟩
      intro j
      have j' : z = u := by simpa [add_assoc,hH] using j
      rw [j',hx] at hz
      have ex : x = y+H := Option.some.inj hz
      have e' : a (some v) = some y := by
        rw [hy,ex,add_assoc,hH,add_zero]
      exact hv (Option.some.inj (hinj _ _ _ e' eu))
  have lower {u v} (e : Broken u v) : ∃ a b, a.val < h ∧ Broken a b ∧
      (a = u ∨ a = u+H) := by
    obtain ⟨t,ht,e'⟩ := exists_low h u
    rcases e' with e' | e'
    · exact ⟨u,v,e' ▸ ht,e,.inl rfl⟩
    · obtain ⟨z,hz⟩ := partner e
      exact ⟨u+H,z,e' ▸ ht,hz,.inr rfl⟩
  obtain ⟨u,v,e⟩ := broken
  obtain ⟨u,v,hu,e,_⟩ := lower e
  have small : ∃ u v : ZMod (2*h), u.val + 1 < h ∧ Broken u v := by
    by_cases huv : u.val+1 < h
    · exact ⟨u,v,huv,e⟩
    obtain ⟨t,s,hts,ets,et⟩ := lower (symm e)
    have ne : t ≠ u := by
      obtain ⟨x,hx,hy,hn⟩ := e
      intro j
      rcases et with ev | ev
      · have evu : v = u := ev.symm.trans j
        rw [evu,hx] at hy
        exact hN (by simpa using (Option.some.inj hy).symm)
      · apply hn
        calc
          v = (v+H)+H := by simp [add_assoc,hH]
          _ = u+H := by rw [← ev,j]
    have nv : t.val ≠ u.val := by
      intro j
      apply ne
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k : ZMod (2*h))) j
    exact ⟨t,s,by omega,ets⟩
  obtain ⟨u,v,hu,e⟩ := small
  obtain ⟨x,hx,hy,hv⟩ := e
  let d := v-u
  have d0 : d ≠ 0 := by
    intro j
    have j' : v = u := sub_eq_zero.mp j
    rw [j',hx] at hy
    exact hN (by simpa using (Option.some.inj hy).symm)
  have dH : d ≠ H := by
    intro j
    exact hv (sub_eq_iff_eq_add.mp j |>.trans (add_comm _ _))
  obtain ⟨s,hs⟩ := hex d d0 dH
  obtain ⟨t,ht',et⟩ := exists_low h (p-x)
  change t = p-x ∨ t = p-x+H at et
  have target : ∀ a', a a' = none →
      a' = some (x+t) ∨ a' = some (x+H+t) := by
    intro a' ea'
    rcases (hpre _).1 ea' with e' | e'
    · rcases et with t0 | t0
      · exact Or.inl (e'.trans (congrArg Option.some (by rw [t0]; abel)))
      · exact Or.inr (e'.trans (congrArg Option.some (by rw [t0]; rw [show x+H+(p-x+H) = p+(H+H) by abel,hH,add_zero])))
    · change a' = some (p+H) at e'
      rcases et with t0 | t0
      · exact Or.inr (e'.trans (congrArg Option.some (by rw [t0]; abel)))
      · exact Or.inl (e'.trans (congrArg Option.some (by rw [t0]; abel)))
  have hd : d+u = v := sub_add_cancel _ _
  apply four_defects a s u d x (x+H) t h0
    (fun z hz => hinj _ _ _ hz hs) (fun z hz => hinj _ _ _ hz hx)
    (fun z hz => hd ▸ hinj _ _ _ hz hy) target
  have hs' := ZMod.val_lt s
  omega

end Even

lemma midpoint_of_order_two (z : ZMod m) (h0 : z ≠ 0) (h2 : z+z = 0) :
    m = 2 * z.val := by
  have hw : (z.val+z.val) % m = 0 := by
    rw [← ZMod.val_add,h2]
    simp
  have hz := ZMod.val_lt z
  have hn : z.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero z).1 h)
  by_cases hh : z.val+z.val < m
  · rw [Nat.mod_eq_of_lt hh] at hw
    omega
  · have e : z.val+z.val = (z.val+z.val-m)+m := by omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at hw
    omega

/-- The sole exceptional cyclic spacing is the antipodal one. -/
theorem avoid_with_two_preimages
    (a : Option (ZMod m) → Option (ZMod m)) (p q : ZMod m)
    (hn : p ≠ q)
    (h0 : ∀ s, a s ≠ some 0)
    (hpre : ∀ s, a s = none ↔ s = some p ∨ s = some q)
    (hinj : ∀ s t d, a s = some d → a t = some d → s = t)
    (hex : ∀ d : ZMod m, d ≠ 0 → ∃ s, a s = some d)
    (hav : ∃ w, Missing a w none) :
    ∃ w, w.length ≤ 2*m ∧ Missing a w none := by
  by_cases hc : a none ≠ some (q-p) ∨ a none ≠ some (p-q)
  · exact avoid_of_nonexceptional a p q hn h0 hpre hinj hex hc
  have e₁ : a none = some (q-p) := Classical.byContradiction fun h => hc (.inl h)
  have e₂ : a none = some (p-q) := Classical.byContradiction fun h => hc (.inr h)
  set d := q-p with hd
  have hdn : d ≠ 0 := sub_ne_zero.mpr hn.symm
  have hde : d = p-q := Option.some.inj (e₁.symm.trans e₂)
  have hs : d+d = 0 := calc
    d+d = (p-q)+(q-p) := congrArg₂ (·+·) hde hd
    _ = 0 := by abel
  obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, k ≠ 0 ∧ m = 2*k :=
    ⟨d.val,fun h => hdn ((ZMod.val_eq_zero d).1 h),midpoint_of_order_two d hdn hs⟩
  have dh : d = midpoint k := by
    have em := midpoint_of_order_two d hdn hs
    have ev : d.val = k := by omega
    unfold midpoint
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun j : ℕ => (j : ZMod (2*k))) ev
  have eq : q = p + midpoint k := by rw [← dh,hd]; abel
  apply avoid_exceptional k a p h0 (by simpa [dh] using e₁)
    (by simpa only [eq] using hpre) hinj _ hav
  intro z hz hz'
  obtain ⟨s,hs'⟩ := hex z hz
  cases s with
  | none =>
    exact False.elim (hz' (Option.some.inj (hs'.symm.trans (by simpa [dh] using e₁))))
  | some s => exact ⟨s,hs'⟩


open Finset in
/-- A defect-one letter missing ring state zero, together with rotation,
has a short avoiding word whenever its target is avoidable. -/
theorem avoid_ring_rank_defect
    (a : Option (ZMod m) → Option (ZMod m))
    (h0 : ∀ s, a s ≠ some 0)
    (hcard : (univ.image a).card = m)
    (hav : ∃ w, Missing a w none) :
    ∃ w, w.length ≤ 2*m ∧ Missing a w none := by
  classical
  have hU : (univ : Finset (Option (ZMod m))).card = m + 1 := by simp
  have him : univ.image a = univ.erase (some 0) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨h0 x,mem_univ _⟩
    · rw [hcard,card_erase_of_mem (mem_univ _),hU]
      omega
  have hnone : a none ≠ none := by
    intro hn
    have hfix : ∀ w, run a w none = none := by
      intro w
      induction w with
      | nil => rfl
      | cons x w ih => cases x <;> simpa [run,rotate,hn] using ih
    obtain ⟨w,hw⟩ := hav
    exact hw none (hfix w)
  obtain ⟨p,hp⟩ : ∃ p, a (some p) = none := by
    have he : none ∈ univ.image a := by simp [him]
    obtain ⟨s,_,hs⟩ := mem_image.mp he
    cases s with
    | none => exact False.elim (hnone hs)
    | some s => exact ⟨s,hs⟩
  by_cases ht : ∃ q : ZMod m, q ≠ p ∧ a (some q) = none
  · obtain ⟨q,hpq,hq⟩ := ht
    have hsame : (univ.erase (some p)).image a = univ.image a := by
      apply le_antisymm (image_mono a (erase_subset _ _))
      intro z hz
      obtain ⟨s,_,rfl⟩ := mem_image.mp hz
      by_cases e : s = some p
      · exact mem_image.mpr ⟨some q,mem_erase.mpr ⟨by simpa using hpq,mem_univ _⟩,
          by simpa [e,hp] using hq⟩
      · exact mem_image.mpr ⟨s,mem_erase.mpr ⟨e,mem_univ _⟩,rfl⟩
    have heq : (univ.erase (some p)).card = ((univ.erase (some p)).image a).card := by
      rw [hsame,hcard,card_erase_of_mem (mem_univ _),hU]
      omega
    have hinj : Set.InjOn a (↑(univ.erase (some p)) : Set (Option (ZMod m))) :=
      (card_image_iff.mp heq.symm)
    apply avoid_with_two_preimages a p q hpq.symm h0 _ _ _ hav
    · intro s
      constructor
      · intro hs
        by_cases ep : s = some p
        · exact Or.inl ep
        · exact Or.inr (hinj (mem_erase.mpr ⟨ep,mem_univ _⟩)
            (mem_erase.mpr ⟨by simpa using hpq,mem_univ _⟩) (hs.trans hq.symm))
      · rintro (rfl | rfl)
        · exact hp
        · exact hq
    · intro s t d hs ht'
      have es : s ≠ some p := by intro e; rw [e,hp] at hs; cases hs
      have et : t ≠ some p := by intro e; rw [e,hp] at ht'; cases ht'
      exact hinj (mem_erase.mpr ⟨es,mem_univ _⟩)
        (mem_erase.mpr ⟨et,mem_univ _⟩) (hs.trans ht'.symm)
    · intro d hd
      have hi : some d ∈ univ.image a := by simp [him,hd]
      obtain ⟨s,_,hs⟩ := mem_image.mp hi
      exact ⟨s,hs⟩
  · have hu : ∀ s, a s = none → s = some p := by
      intro s hs
      cases s with
      | none => exact False.elim (hnone hs)
      | some s =>
        by_contra h
        exact ht ⟨s,by simpa using h,hs⟩
    have hstart : Missing a [false] (some 0) := fun x => h0 x
    have hrotate := missing_turns a hstart p
    refine ⟨([false] ++ turns p) ++ [false], ?_,
      missing_defect a (by simpa using hrotate) hu⟩
    have hp' := ZMod.val_lt p
    simp [turns]
    omega


def shift (r : ZMod m) : Option (ZMod m) ≃ Option (ZMod m) where
  toFun x := x.map (· + r)
  invFun x := x.map (· - r)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

lemma shift_rotate (r : ZMod m) (x : Option (ZMod m)) :
    shift r (rotate x) = rotate (shift r x) := by
  cases x <;> simp [shift,rotate,add_assoc,add_comm,add_left_comm]

def normalize (a : Option (ZMod m) → Option (ZMod m)) (r : ZMod m) :
    Option (ZMod m) → Option (ZMod m) :=
  fun x => (shift r).symm (a (shift r x))

lemma shift_run (a : Option (ZMod m) → Option (ZMod m)) (r : ZMod m)
    (w : List Bool) (x : Option (ZMod m)) :
    shift r (run (normalize a r) w x) = run a w (shift r x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [run,ih,normalize]
    · simp [run,ih,shift_rotate]

open Finset in
/-- A permutation letter having one fixed point and a cycle on all
other states, together with a defect-one letter: the fixed point, if
avoidable, can be avoided in at most twice the ring length. -/
theorem avoid_fixed_point
    (a : Option (ZMod m) → Option (ZMod m))
    (hcard : (univ.image a).card = m)
    (hav : ∃ w, Missing a w none) :
    ∃ w, w.length ≤ 2*m ∧ Missing a w none := by
  classical
  have hmiss : ∃ x, ∀ y, a y ≠ x := by
    by_contra! h
    have eq : univ.image a = univ := by
      ext x
      obtain ⟨y,hy⟩ := h x
      simp only [mem_univ,iff_true]
      exact mem_image.mpr ⟨y,mem_univ _,hy⟩
    rw [eq,card_univ,Fintype.card_option,ZMod.card] at hcard
    omega
  obtain ⟨x,hx⟩ := hmiss
  cases x with
  | none =>
    exact ⟨[false],by have := NeZero.ne m; simp; omega,fun y => hx y⟩
  | some r =>
    have hnor : ∀ y, normalize a r y ≠ some 0 := by
      intro y hy
      apply hx (shift r y)
      have hh := congrArg (shift r) hy
      simpa [normalize,shift] using hh
    have hset : univ.image (normalize a r) =
        (univ.image a).image (shift r).symm := by
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨a (shift r y),⟨shift r y,rfl⟩,hy⟩
      · rintro ⟨y,⟨z,rfl⟩,hy⟩
        exact ⟨(shift r).symm z,by simpa [normalize] using hy⟩
    have hcn : (univ.image (normalize a r)).card = m := by
      rw [hset, card_image_of_injective _ (shift r).symm.injective,hcard]
    have hp : ∀ w, Missing a w none ↔ Missing (normalize a r) w none := by
      intro w
      constructor
      · intro hh y hy
        apply hh (shift r y)
        rw [← shift_run,hy]
        rfl
      · intro hh y hy
        apply hh ((shift r).symm y)
        apply (shift r).injective
        rw [shift_run,Equiv.apply_symm_apply,hy]
        rfl
    obtain ⟨w,hw,ha⟩ := avoid_ring_rank_defect (normalize a r) hnor hcn
      (hav.imp fun v hv => (hp v).mp hv)
    exact ⟨w,hw,(hp w).mpr ha⟩

end TruthMines.AvoidingRing
