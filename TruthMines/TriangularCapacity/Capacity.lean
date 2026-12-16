import TruthMines.ShannonCapacitySevenCycle.StrongProductCapacity
import TruthMines.TriangularCapacity.Recursion

/-!
# An inverse-linear additive error for the Shannon capacity of triangular graphs

We use the existing definition of Shannon capacity via strong graph
powers. Vertices of the triangular graph are unordered pairs. Two
different vertices are adjacent exactly when they share an element.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.ShannonCapacitySevenCycle

namespace TruthMines.TriangularCapacity

abbrev Pair (n : ℕ) := {s : Finset (Fin n) // #s = 2}

def triangular (n : ℕ) : SimpleGraph (Pair n) where
  Adj x y := x ≠ y ∧ ∃ a ∈ x.val, a ∈ y.val
  symm := ⟨by rintro x y ⟨h,a,hx,hy⟩; exact ⟨h.symm,a,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n k : ℕ}

private theorem overlap {x y : Pair n} :
    (x = y ∨ (triangular n).Adj x y) ↔ ∃ a ∈ x.val, a ∈ y.val := by
  constructor
  · rintro (rfl|adj)
    · obtain ⟨a,ha⟩ := card_pos.mp (by rw [x.property]; decide : 0 < #x.val)
      exact ⟨a,ha,ha⟩
    · exact adj.2
  · intro h
    exact or_iff_not_imp_left.mpr fun ne => ⟨ne,h⟩

private theorem indep_lower (C : Code (A := Unit) (X := Fin n) (fun _ => True) (Fin k)) :
    Fintype.card C.I ≤ (strongPower (triangular n) k).indepNum := by
  let f : C.I → Fin k → Pair n := fun i j =>
    ⟨univ.image (C.box i j ()), by rw [card_image_of_injective _ (symbol_injective C i j)]
                                   simp⟩
  have coll (i j : C.I)
      (h : ∀ t, f i t = f j t ∨ (triangular n).Adj (f i t) (f j t)) : i = j := by
    have e (t : Fin k) : ∃ a b, C.box i t () a = C.box j t () b := by
      obtain ⟨x,hx,hy⟩ := overlap.mp (h t)
      obtain ⟨a,_,ea⟩ := mem_image.mp hx
      obtain ⟨b,_,eb⟩ := mem_image.mp hy
      exact ⟨a,b,ea.trans eb.symm⟩
    choose a b he using e
    exact (C.sep i j (fun t _ => a t) (fun t _ => b t) (fun t => funext fun _ => he t)).1
  have inj : Function.Injective f := fun i j h => coll i j (fun t => .inl (congrFun h t))
  have hs : (strongPower (triangular n) k).IsIndepSet (↑(univ.image f) : Set _) := by
    rw [isIndepSet_iff]
    intro x hx y hy ne adj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ne (congrArg f (coll i j adj.2))
  simpa [card_image_of_injective _ inj] using hs.card_le_indepNum

private theorem volume (n k : ℕ) :
    (strongPower (triangular n) k).indepNum * 2^k ≤ n^k := by
  obtain ⟨s,hs,cs⟩ := (strongPower (triangular n) k).exists_isNIndepSet_indepNum
  rw [isIndepSet_iff] at hs
  let I := (x : ↥s) × ((i : Fin k) → ↥(x.val i).val)
  let f : I → Fin k → Fin n := fun p i => (p.2 i).val
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have xy : x = y := by
      apply Subtype.ext
      by_contra ne
      apply hs x.property y.property ne
      refine ⟨ne, fun i => overlap.mpr ⟨_,(u i).property,?_⟩⟩
      have e : (u i).val = (v i).val := congrFun h i
      rw [e]
      exact (v i).property
    subst y
    have uv : u = v := funext fun i => Subtype.ext (congrFun h i)
    rw [uv]
  have c := Fintype.card_le_of_injective f inj
  have count : ∀ x : ↥s, Fintype.card ((i : Fin k) → ↥(x.val i).val) = 2^k := by
    intro x
    simp [Fintype.card_pi, (x.val _).property]
  simpa [I, Fintype.card_sigma, count, cs] using c

private theorem root_le (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((strongPower (triangular n) k).indepNum : ℝ) ≤
      shannonCapacity (triangular n) ^ k := by
  have h : ((strongPower (triangular n) k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤
      shannonCapacity (triangular n) :=
    le_ciSup (bddAbove_shannonCapacity_range _) ⟨k,hk⟩
  have p := pow_le_pow_left₀ (by positivity) h k
  rwa [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at p

private theorem code_le_capacity {r : ℝ} (h : Full (Fin n) r) :
    r ≤ shannonCapacity (triangular n) := by
  let a := shannonCapacity (triangular n)
  have nonneg : 0 ≤ a := by
    have h1 := root_le n (k := 1) one_pos
    rw [pow_one] at h1
    exact (Nat.cast_nonneg _).trans h1
  by_contra! hlt
  change a < r at hlt
  let y := (a+r)/2
  have py : 0 < y := by unfold y; linarith
  have yr : y < r := by unfold y; linarith
  obtain ⟨_,c,hc,codes⟩ := h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1+1/c) ((one_lt_div py).mpr yr)
  have pm : 0 < m := by
    by_contra! z
    rw [show m = 0 by omega, pow_zero] at hm
    linarith [show 0 < 1 / c by positivity]
  obtain ⟨C,hC⟩ := codes (Fin m)
  rw [Fintype.card_fin] at hC
  have e : c * r^m ≤ y^m := hC.trans ((Nat.cast_le.mpr (indep_lower C)).trans
    ((root_le n pm).trans (pow_le_pow_left₀ nonneg (by unfold y; linarith) m)))
  have big : 1/c < (r/y)^m := by linarith
  rw [div_pow, div_lt_div_iff₀ hc (pow_pos py m), one_mul, mul_comm _ c] at big
  exact big.not_ge e

/-- Uniform two-sided estimate for the strong-power Shannon capacity of
the line graph of the complete graph on n vertices. -/
theorem triangular_capacity (n : ℕ) :
    (n : ℝ)/2 - 128/n ≤ shannonCapacity (triangular n) ∧
      shannonCapacity (triangular n) ≤ (n : ℝ)/2 := by
  obtain ⟨r,h,e⟩ := rate_lower n
  refine ⟨e.trans (code_le_capacity h), ?_⟩
  unfold shannonCapacity
  refine ciSup_le ?_
  rintro ⟨k,hk⟩
  change ((strongPower (triangular n) k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤ _
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne', div_pow,
    le_div_iff₀ (by positivity)]
  exact_mod_cast volume n k

end TruthMines.TriangularCapacity
