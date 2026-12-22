module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.SourceLists

/-!
# Absolute wire clocks for the two prefix-network constructions

The word of each batch output and its clock come from the very same
existing product gate. The last output of a reconstructed group is
passed through, including at odd lengths.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {R S K V : Type*} {m : ℕ}

abbrev wval (D : CircuitDag K V m) (x : LiveWire D) := word D x.val
abbrev tick (D : CircuitDag K V m) (x : LiveWire D) := arrival D x.val
def clockStep (t u : ℕ) := max t u+1
def By {A : Type*} (f : A → ℕ) (xs : List A) (t : ℕ) := ∀ x∈xs, f x≤t

theorem By.mono {A : Type*} {f : A → ℕ} {xs : List A} {s t : ℕ} (h : By f xs s)
    (hst : s≤t) : By f xs t := fun a ha => (h a ha).trans hst

theorem By.append {A : Type*} {f : A → ℕ} {xs ys : List A} {t : ℕ}
    (h : By f xs t) (g : By f ys t) : By f (xs++ys) t := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h z hz
  · exact g z hz

theorem pair_map (f : R → S) : ∀ xs : List R,
    pairRequests (xs.map f) = (pairRequests xs).map (Request.map f)
  | [] => by simp [pairRequests]
  | [x] => by simp [pairRequests,Request.map]
  | x::y::xs => by simp [pairRequests,Request.map,pair_map f xs]

theorem pair_clock (f : R → ℕ) : ∀ (xs : List R) (t : ℕ), By f xs t →
    By (Request.read f clockStep) (pairRequests xs) (t+1)
  | [], t, _ => by simp [pairRequests,By]
  | [x], t, h => by
    intro v hv; simp [pairRequests] at hv; subst v
    exact (h x (by simp)).trans (Nat.le_succ _)
  | x::y::xs, t, h => by
    intro v hv
    rcases List.mem_cons.mp (show v∈_ :: pairRequests xs from hv) with rfl | hv
    · exact Nat.succ_le_succ (max_le (h x (by simp)) (h y (by simp)))
    · exact pair_clock f xs t (fun z hz => h z (by simp [hz])) v hv

theorem fill_clock (f : R → ℕ) : ∀ (xs ys : List R) (p : Option R) (t : ℕ),
    By f xs t → By f ys t → (∀ v, p=some v → f v≤t) →
    By (Request.read f clockStep) (fillRequests p xs ys) (t+1)
  | [], ys, p, t, _, _, _ => by simp [By,fillRequests]
  | x::xs, [], p, t, _, _, _ => by simp [By,fillRequests]
  | [x], y::ys, p, t, _, h, _ => by
    intro v hv; simp [fillRequests] at hv; subst v
    exact (h y (by simp)).trans (Nat.le_succ _)
  | x::z::xs, y::ys, p, t, h, k, l => by
    intro v hv
    simp only [fillRequests] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · cases p with
      | none => exact (h x (by simp)).trans (Nat.le_succ _)
      | some a => exact Nat.succ_le_succ (max_le (l a rfl) (h x (by simp)))
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact (k y (by simp)).trans (Nat.le_succ _)
      · exact fill_clock f xs ys (some y) t (fun a ha => h a (by simp [ha]))
          (fun a ha => k a (by simp [ha])) (by intro a ha; cases ha; exact k y (by simp)) v hv

variable [CommRing K] {D : CircuitDag K V m}

@[simp] theorem keep_word {w t} (E : Ext D w t) (v : LiveWire D) :
    wval E.dag (E.keep v) = wval D v := E.ordered _

@[simp] theorem keep_tick {w t} (E : Ext D w t) (v : LiveWire D) :
    tick E.dag (E.keep v) = tick D v := E.liftTime _

@[simp] theorem map_keep_word {w t} (E : Ext D w t) (xs : List (LiveWire D)) :
    (xs.map E.keep).map (wval E.dag)=xs.map (wval D) := by
  simp [List.map_map,Function.comp_def]

theorem By.keep {w t b} (E : Ext D w t) {xs : List (LiveWire D)} (h : By (tick D) xs b) :
    By (tick E.dag) (xs.map E.keep) b := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  simpa using h a ha

@[simp] theorem pair_keep_words {w t} (E : Ext D w t) (xs : List (LiveWire D)) :
    (pairRequests (xs.map E.keep)).map (Request.read (wval E.dag) (·++·)) =
      (pairRequests xs).map (Request.read (wval D) (·++·)) := by
  rw [pair_map]
  simp [List.map_map,Function.comp_def]

omit [CommRing K] in
private theorem proj₁ (q : Request (LiveWire D)) :
    (q.read (info D) combineInfo).1 = q.read (wval D) (·++·) := by cases q <;> rfl
omit [CommRing K] in
private theorem proj₂ (q : Request (LiveWire D)) :
    (q.read (info D) combineInfo).2 = q.read (tick D) clockStep := by cases q <;> rfl

structure Layer (D : CircuitDag K V m) (qs : List (Request (LiveWire D))) (T : ℕ) where
  ext : Ext D ((qs.map Request.cost).sum) T
  out : List (LiveWire ext.dag)
  words : out.map (wval ext.dag) = qs.map (Request.read (wval D) (·++·))
  clocks : out.map (tick ext.dag) = qs.map (Request.read (tick D) clockStep)
  ready : By (tick ext.dag) out T

theorem makeLayer (qs : List (Request (LiveWire D))) (T : ℕ)
    (h : By (Request.read (tick D) clockStep) qs T) : Nonempty (Layer D qs T) := by
  obtain ⟨E,outs,he⟩ := batch qs T (fun q hq => (proj₂ q).le.trans (h q hq))
  have left := congrArg (List.map Prod.fst) he
  have right := congrArg (List.map Prod.snd) he
  simp only [List.map_map, Function.comp_def,proj₁,proj₂] at left right
  change outs.map (tick E.dag) = qs.map (Request.read (tick D) clockStep) at right
  refine ⟨⟨E,outs,left,right,?_⟩⟩
  intro x hx
  have hh : tick E.dag x ∈ outs.map (tick E.dag) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [right] at hh
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hh
  exact eq ▸ h q hq

end TruthMines.Core.Complexity.DivisionFree.Prefix
