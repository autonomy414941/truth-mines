module

public import TruthMines.Results.PrescribedBases.Boundary

/-! # Choosing the finite design before the modulus is given -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

structure Plan (V S : Type) (q b k : ℕ) extends Grid V S (Pos k) q b where
  d : V → Fin k → ℤ
  w : V → ℤ
  free : ∀ (A : Finset V) (f : Pos k ↪ V), (∃ i, f i ∉ A) → Free (atop (mask A w) d) f

theorem plan (T : Type) [Fintype T] {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∃ (B : Layer T (k+1)) (b : ℕ)
      (D : Plan (B.join B).Vertex (Band T (k+1)) (B.q * B.q) b k) (H : Finset ℕ),
      C * H.card ≤ B.q * B.q ∧
      ∀ j < B.q * B.q, j ∉ H → Interior D.ok b (k+2) j := by
  let b := 8 * C * (k+2) + 1
  let L := 4 * C * b + b
  have hh : 2 ≤ k+1 := by omega
  obtain ⟨B, t, hL, hm⟩ := Buckets.clean_layer (T := T) hh b L (4 * C * b)
  let e : Pos k ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by simp [Pos])
  obtain ⟨E, hE⟩ := Buckets.grid hh b B t e
  obtain ⟨G, _⟩ := (B.join B).design t.1 e
  obtain ⟨F, _⟩ := G.extend
  refine ⟨B,b,⟨E,F.d,F.w,F.free⟩,?_⟩
  change ∃ H : Finset ℕ, C * H.card ≤ B.q * B.q ∧
    ∀ j < B.q * B.q, j ∉ H → Interior E.ok b (k+2) j
  rw [hE]
  exact interior_cells _ (Nat.succ_pos _) (Nat.le_succ _) ((Nat.le_add_right ..).trans hL)
    ((Nat.le_add_left ..).trans hL) hm

namespace Plan

variable {V S : Type} {q b k : ℕ} (D : Plan V S q b k)

abbrev good := FullBucket D.ok b

abbrev Pick (S : Type) (b k : ℕ) := (Fin b × S) × Pos k

noncomputable def read (r : ZMod q) (v : V) : Option (Pick S b k) :=
  Function.extend (fun a : Pick S b k => D.edge r a.1 a.2) some (fun _ => none) v

lemma read_edge {s : ZMod q} (hs : D.good s) (e : Fin b × S) (i : Pos k) :
    D.read s (D.edge s e i) = some (e,i) :=
  (D.matching s hs).extend_apply some (fun _ => none) (e,i)

variable [Fintype V]

noncomputable def used (r : ZMod q) : Finset V :=
  univ.filter fun v => D.good r ∧ ∃ e i, D.edge r e i = v

lemma incident {s : ZMod q} (hs : D.good s) (e : Fin b × S) (i : Pos k) :
    D.edge s e i ∈ D.used s := mem_filter.mpr ⟨mem_univ _, hs, e, i, rfl⟩

lemma free_other {s : ZMod q} (hs : D.good s) (e : Fin b × S) {r : ZMod q}
    (hr : r ≠ s) : Free (atop (mask (D.used r) D.w) D.d) (D.edge s e) := by
  apply D.free
  by_contra! h
  have hi (i) := (mem_filter.mp (h i)).2
  exact hr (D.unique s hs e r (hi none).1 (fun i => by
    obtain ⟨f, j, hj⟩ := (hi i).2
    exact ⟨f, j, hj.symm⟩)).symm

end Plan

end TruthMines.Results.PrescribedBases
