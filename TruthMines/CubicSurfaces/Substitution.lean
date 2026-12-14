import TruthMines.CubicSurfaces.Variables

/-! # Independent choices in finitely many plane blocks -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {m : ℕ}

def update (a : Slot m → ℚ) (i : Fin m) (z : Plane) : Slot m → ℚ
  | none => a none
  | some (j,k) => if j = i then z k else a (some (j,k))

def entry (a : Slot m → ℚ) (i : Fin m) : Slot m → Curve
  | none => C (a none)
  | some (j,k) => if j = i then X k else C (a (some (j,k)))

def subs (a : Slot m → ℚ) (i : Fin m) := eval₂Hom C (entry a i)

lemma subs_eval (p : MvPolynomial (Slot m) ℚ) (a : Slot m → ℚ) (i : Fin m)
    (z : Plane) : eval z (subs a i p) = eval (update a i z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [subs]
  | add p r hp hr => simp [hp,hr]
  | mul_X p j hp =>
    have he : eval z (subs a i (X j)) = update a i z j := by
      match j with
      | none => simp [entry,update,subs]
      | some (k,l) => by_cases h : k = i <;> simp [entry,update,subs,h]
    rw [map_mul,map_mul,hp,he,map_mul,eval_X]

lemma subs_degree (p : MvPolynomial (Slot m) ℚ) :
    ∃ d : ℕ, ∀ a i, (subs a i p).totalDegree ≤ d := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => by simp [subs]⟩
  | add p r hp hr =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hr
    refine ⟨max d e, fun a i => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hd a i) (he a i))
  | mul_X p j hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1, fun a i => ?_⟩
    rw [map_mul]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add (hd a i) ?_)
    match j with
    | none => simp [subs,entry]
    | some (k,l) => by_cases h : k = i <;> simp [subs,entry,h]

lemma simultaneous {p : MvPolynomial (Slot m) ℚ} {d X : ℕ} {a : Slot m → ℚ}
    (hd : ∀ a i, (subs a i p).totalDegree ≤ d) (ha : eval a p ≠ 0)
    {s : Finset Point} (hs : 0 < #s) (hsp : Sparse proj d s X) (hX : d < X)
    (r : Finset (Fin m)) :
    ∃ b : Slot m → ℚ, b none = a none ∧ eval b p ≠ 0 ∧
      ∀ i ∈ r, ∃ x ∈ s, ∀ j, b (some (i,j)) = proj x j := by
  induction r using Finset.induction_on with
  | empty => exact ⟨a,rfl,ha,by simp⟩
  | @insert i r hi ih =>
    obtain ⟨b,hb,hb',hs'⟩ := ih
    have hg : subs b i p ≠ 0 := by
      intro he
      let z := fun j => b (some (i,j))
      have hu : update b i z = b := by
        funext q
        match q with
        | none => rfl
        | some (j,k) => by_cases h : j = i <;> simp [update,z,h]
      have h := subs_eval p b i z
      rw [hu,he,map_zero] at h
      exact hb' h.symm
    obtain ⟨x,hx,he⟩ := hsp.avoid hX hs _ hg (hd b i)
    rw [subs_eval] at he
    refine ⟨update b i (proj x),hb,he,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hr
    · exact ⟨x,hx,fun _ => by simp [update]⟩
    have hn : j ≠ i := fun e => hi (e ▸ hr)
    obtain ⟨y,hy,hy'⟩ := hs' j hr
    exact ⟨y,hy,fun k => by simp [update,hn,hy']⟩

end CubicSurfaces
