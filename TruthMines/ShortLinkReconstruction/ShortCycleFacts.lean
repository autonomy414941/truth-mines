module

public import TruthMines.ShortLinkReconstruction.Cycles
public import TruthMines.ShortLinkReconstruction.DualForest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Source-star cycle coordinates and their forced squares
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

private def squareNext : Fin 4 ≃ Fin 4 where
  toFun i := i + 1
  invFun i := i - 1
  left_inv := by decide
  right_inv := by decide

private theorem square_orbit : ∀ i j : Fin 4,
    ∃ k : Fin 4, (squareNext.symm^[k.val]) i = j := by
  decide

/-- Opposite corners of a chordless four-cycle already force the full
two-vertex carrier. No planarity, orientability, or coloring is used. -/
theorem chordless_square_carrier_two {X : Type*} [DecidableEq X] (T : Fin 4 → Finset X)
    (ht : ∀ i, (T i).card = 4)
    (hnext : ∀ i, (T i ∩ T (i + 1)).card = 3)
    (hop : (T 0 ∩ T 2).card ≤ 2) :
    ((T 0).filter fun x => ∀ i, x ∈ T i).card = 2 := by
  classical
  let R := (T 0).filter fun x => ∀ i, x ∈ T i
  let A (i : Fin 4) := T i \ R
  have hR (i : Fin 4) : R ⊆ T i := fun x hx => (Finset.mem_filter.mp hx).2 i
  have hRo : R ⊆ T 0 ∩ T 2 := Finset.subset_inter (hR 0) (hR 2)
  have hn : R.card ≤ 2 := (Finset.card_le_card hRo).trans hop
  have hno (x : X) : ¬ ∀ i, x ∈ A i := by
    intro h
    have hm : x ∈ R := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (h 0)).1, fun i => (Finset.mem_sdiff.mp (h i)).1⟩
    exact (Finset.mem_sdiff.mp (h 0)).2 hm
  have hstep (i : Fin 4) : (A (squareNext i) \ A i).card ≤ 1 := by
    change ((T (i + 1) \ R) \ (T i \ R)).card ≤ 1
    have hset : (T (i + 1) \ R) \ (T i \ R) = T (i + 1) \ T i := by
      ext x
      simp only [Finset.mem_sdiff]
      have h := fun (hx : x ∈ R) => hR i hx
      tauto
    rw [hset, Finset.card_sdiff, ht, hnext]
  have horbit (i j : Fin 4) : ∃ k : ℕ, (squareNext.symm^[k]) i = j := by
    obtain ⟨k, hk⟩ := square_orbit i j
    exact ⟨k.val, hk⟩
  have hbound : (Finset.univ.biUnion A).card ≤ 4 := by
    simpa using carrier_zero_card_union_le squareNext A horbit hstep hno
  have hpair : A 0 ∪ A 2 ⊆ Finset.univ.biUnion A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩
    · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, h⟩
  have hU := (Finset.card_le_card hpair).trans hbound
  have hI : A 0 ∩ A 2 = (T 0 ∩ T 2) \ R := by
    ext x
    simp only [A, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hC (i : Fin 4) : (A i).card = 4 - R.card := by
    rw [show A i = T i \ R from rfl, Finset.card_sdiff_of_subset (hR i), ht]
  have hcnt := Finset.card_union_add_card_inter (A 0) (A 2)
  rw [hC, hC, hI, Finset.card_sdiff_of_subset hRo] at hcnt
  change R.card = 2
  omega

/-- Successor modulo the size of an inhabited finite ordinal. -/
def cycleSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cyclePred {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> have := i.isLt <;> omega⟩

theorem cycleSucc_cyclePred {n : ℕ} (i : Fin n) : cycleSucc (cyclePred i) = i := by
  apply Fin.ext
  have hi := i.isLt
  change ((if i.val = 0 then n - 1 else i.val - 1) + 1) % n = i.val
  split
  · rename_i h
    rw [show n - 1 + 1 = n by omega, Nat.mod_self, h]
  · rename_i h
    rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

theorem cyclePred_cycleSucc {n : ℕ} (i : Fin n) : cyclePred (cycleSucc i) = i := by
  apply Fin.ext
  have hi := i.isLt
  change (if (i.val + 1) % n = 0 then n - 1 else (i.val + 1) % n - 1) = i.val
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self]
    simp
    omega

/-- The successor permutation on an arbitrary finite cyclic index set. -/
def cycleEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := cycleSucc
  invFun := cyclePred
  left_inv := cyclePred_cycleSucc
  right_inv := cycleSucc_cyclePred

theorem cycle_neighbours_distinct {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclePred i ≠ cycleSucc i := by
  intro h
  have h' := congrArg Fin.val h
  have hi := i.isLt
  change (if i.val = 0 then n - 1 else i.val - 1) = (i.val + 1) % n at h'
  by_cases hl : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hl] at h'
    split at h' <;> omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at h'
    split at h' <;> omega

/-- One obtains a graph cycle with an explicit index set from any finite,
connected simple graph whose every vertex has two distinct neighbours and
no others. -/
theorem finite_connected_degree_two_coordinates {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected)
    (hD : ∀ a : V, ∃ b c : V, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧
      ∀ d, G.Adj a d → d = b ∨ d = c) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, G.Adj (e i) (e (cycleSucc i)) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hEv (a : V) : Even (G.degree a) := by
    obtain ⟨b, c, hbc, hab, hac, h⟩ := hD a
    have he : G.neighborFinset a = {b, c} := by
      ext d
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨h d, fun hd => hd.elim (fun e => e.symm ▸ hab) (fun e => e.symm ▸ hac)⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
    simp [hbc]
  have hn : ¬ G.IsAcyclic := by
    intro hA
    obtain ⟨a⟩ := hc.nonempty
    obtain ⟨b, _, _, hab, _, _⟩ := hD a
    exact even_forest_edgeless G hA hEv hab
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hn
  obtain ⟨a, p, hp⟩ := hn
  have hlen : 3 ≤ p.length := hp.three_le_length
  let f (i : Fin p.length) := p.getVert i.val
  have hInj : Function.Injective f := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 from by have := i.isLt; omega)
      (show j.val ≤ p.length - 1 from by have := j.isLt; omega) h)
  have hStep (i : Fin p.length) : G.Adj (f i) (f (cycleSucc i)) := by
    change G.Adj (p.getVert i.val) (p.getVert ((i.val + 1) % p.length))
    have hh := p.adj_getVert_succ i.isLt
    by_cases h : i.val + 1 < p.length
    · rwa [Nat.mod_eq_of_lt h]
    · have h' : i.val + 1 = p.length := by omega
      rw [h', Nat.mod_self, p.getVert_zero]
      simpa [h', p.getVert_length] using hh
  have hMax : ∀ ⦃a b c d : V⦄, b ≠ c → G.Adj a b → G.Adj a c → G.Adj a d →
      d = b ∨ d = c := by
    intro a b c d hab hb hc' hd
    obtain ⟨b₀, c₀, _, _, _, h⟩ := hD a
    rcases h b hb with eb | eb <;> rcases h c hc' with ec | ec
    · exact (hab (eb.trans ec.symm)).elim
    · exact (h d hd).elim (fun ed => Or.inl (ed.trans eb.symm)) (fun ed => Or.inr (ed.trans ec.symm))
    · exact (h d hd).elim (fun ed => Or.inr (ed.trans ec.symm)) (fun ed => Or.inl (ed.trans eb.symm))
    · exact (hab (eb.trans ec.symm)).elim
  let i₀ : Fin p.length := ⟨0, by omega⟩
  have hRange : Set.range f = Set.univ := by
    apply exhausts_connected_degree_two G hc (Set.range f) (f i₀) ⟨i₀, rfl⟩ hMax
    rintro _ ⟨i, rfl⟩
    have hrev : G.Adj (f (cyclePred i)) (f i) := by
      simpa only [cycleSucc_cyclePred] using hStep (cyclePred i)
    exact ⟨f (cyclePred i), ⟨cyclePred i, rfl⟩, f (cycleSucc i), ⟨cycleSucc i, rfl⟩,
      fun h => cycle_neighbours_distinct hlen i (hInj h), hrev.symm, hStep i⟩
  have hSurj : Function.Surjective f := Set.range_eq_univ.mp hRange
  let E : Fin p.length ≃ V := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hCard : p.length = Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_congr E
  have hE : ∃ e : Fin p.length ≃ V, ∀ i, G.Adj (e i) (e (cycleSucc i)) := ⟨E, hStep⟩
  rw [← hCard]; exact hE

#print axioms chordless_square_carrier_two
#print axioms finite_connected_degree_two_coordinates

end TruthMines.ShortLinkReconstruction
