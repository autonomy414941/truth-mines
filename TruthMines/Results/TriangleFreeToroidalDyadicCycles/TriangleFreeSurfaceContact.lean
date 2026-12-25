module

public import Mathlib.Data.Nat.Find
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfacePaths

/-!
# The first-contact reduction

A short outside walk cannot meet a checked scaffold internally if a table
forbids its first contact from either end. The least contact index ensures the
two walks used with the table have disjoint interiors.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

private theorem support_tail_index {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support.tail) :
    ∃ i, 0 < i ∧ i ≤ p.length ∧ p.getVert i = x := by
  obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hx
  have hbound : j + 1 ≤ p.length := by
    rw [List.length_tail, p.length_support] at hj
    omega
  refine ⟨j + 1, by omega, hbound, ?_⟩
  rw [p.getVert_eq_support_getElem hbound]
  simpa only [List.getElem_tail] using hval

private theorem checked_tail_avoids_start {n : ℕ} {V : Type*}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {path : List (Fin n)}
    (f : Fin n → V) (hinj : Function.Injective f) (hc : CheckedPath edge s t path) :
    f s ∉ (path.map f).tail := by
  cases path with
  | nil => simp
  | cons x xs =>
    have hx : x = s := by simpa using hc.1
    subst x
    have hnd := List.Nodup.map hinj hc.2.2.1
    exact (List.nodup_cons.mp hnd).1

/-- A table supplies a compatible scaffold path at every allowed contact site
for each outside segment length from one to three. -/
def HasContactTable {n : ℕ} (edge : Fin n → Fin n → Bool) (anchor : Fin n)
    (allowed : Fin n → Prop) : Prop :=
  ∀ t : Fin n, allowed t → ∀ k : ℕ, 0 < k → k ≤ 3 →
    ∃ path, ClosesDyadic edge anchor t k path

/-- If the outside walk meets the scaffold at an interior index, its corresponding
label must be in the domain of the contact table. -/
def HasAllowedContacts {n : ℕ} {V : Type*} {G : SimpleGraph V} {u v : V}
    (f : Fin n → V) (p : G.Walk u v) (allowed : Fin n → Prop) : Prop :=
  ∀ k : ℕ, 0 < k → k < p.length → ∀ t : Fin n, p.getVert k = f t → allowed t

/-- A specified first contact with an injective chart closes a dyadic cycle
when its interior-disjoint chart path has a checked length. -/
theorem first_contact_forces_dyadic {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {finish : V} {path : List (Fin n)}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f s) finish) (hp : p.IsPath) (i : ℕ)
    (hi : i ≤ p.length) (htv : f t = p.getVert i)
    (hfirst : ∀ j, 0 < j → j < i → p.getVert j ∉ Set.range f)
    (hpath : ClosesDyadic edge s t i path) : HasShortDyadicCycle G := by
  let q : G.Walk (f t) (f s) := (p.take i).reverse.copy htv.symm rfl
  have htake : (p.take i).length = i := by
    rw [SimpleGraph.Walk.take_length, min_eq_left hi]
  have hqLen : q.length = i := by simp [q, htake]
  have hdisj : (path.map f).tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro x hxPath hxQ
    have hxScaffold : x ∈ Set.range f := by
      obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.mem_of_mem_tail hxPath)
      exact ⟨a, ha⟩
    have hxPrefix : x ∈ (p.take i).reverse.support.tail := by simpa [q] using hxQ
    obtain ⟨j, hj₀, hjLength, hjx⟩ := support_tail_index _ hxPrefix
    have hji : j ≤ i := by simpa [htake] using hjLength
    have hxGet : p.getVert (i - j) = x := by
      rw [SimpleGraph.Walk.getVert_reverse, htake, SimpleGraph.Walk.take_getVert,
        min_eq_right (by omega : i - j ≤ i)] at hjx
      exact hjx
    by_cases hzero : i - j = 0
    · have hxStart : x = f s := by simpa [hzero] using hxGet.symm
      exact checked_tail_avoids_start f hinj hpath.1 (hxStart ▸ hxPath)
    · exact hfirst (i - j) (by omega) (by omega) (hxGet.symm ▸ hxScaffold)
  exact checkedPath_closes_external f hinj hEdge q (by simpa [q] using (hp.take i).reverse)
    hdisj (by simpa only [hqLen] using hpath)

/-- A contact within three edges from the start can be shortened to the first
contact, then closed using the appropriate table row. -/
theorem early_contact_forces_dyadic {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s : Fin n} {finish : V} {allowed : Fin n → Prop}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f s) finish) (hp : p.IsPath)
    (htable : HasContactTable edge s allowed) (hall : HasAllowedContacts f p allowed)
    (hearly : ∃ k, 0 < k ∧ k < p.length ∧ k ≤ 3 ∧ p.getVert k ∈ Set.range f) :
    HasShortDyadicCycle G := by
  classical
  obtain ⟨k, hk₀, hkP, hk₃, hkScaffold⟩ := hearly
  let contact : ℕ → Prop := fun i => 0 < i ∧ i < p.length ∧ p.getVert i ∈ Set.range f
  have hk : contact k := ⟨hk₀, hkP, hkScaffold⟩
  have hex : ∃ i, contact i := ⟨k, hk⟩
  let i := Nat.find hex
  have hi : contact i := Nat.find_spec hex
  have hik : i ≤ k := Nat.find_min' hex hk
  obtain ⟨t, htv⟩ := hi.2.2
  obtain ⟨path, hpath⟩ := htable t (hall i hi.1 hi.2.1 t htv.symm) i hi.1 (by omega)
  apply first_contact_forces_dyadic f hinj hEdge p hp i hi.2.1.le htv ?_ hpath
  intro j hj hjLt hjChart
  have hEarlier : contact j := ⟨hj, by have := hi.2.1; omega, hjChart⟩
  have := Nat.find_min' hex hEarlier
  omega

/-- With checked tables at both endpoints, an outside path of length at most seven
cannot have an interior scaffold contact unless the ambient graph has a dyadic cycle. -/
theorem two_sided_contact_forces_dyadic {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {allowedS allowedT : Fin n → Prop}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f s) (f t)) (hp : p.IsPath) (hlen : p.length ≤ 7)
    (hS : HasContactTable edge s allowedS) (hT : HasContactTable edge t allowedT)
    (hSp : HasAllowedContacts f p allowedS) (hTp : HasAllowedContacts f p.reverse allowedT)
    (hcontact : ∃ k, 0 < k ∧ k < p.length ∧ p.getVert k ∈ Set.range f) :
    HasShortDyadicCycle G := by
  obtain ⟨k, hk0, hkEnd, hkScaffold⟩ := hcontact
  by_cases hk : k ≤ 3
  · exact early_contact_forces_dyadic f hinj hEdge p hp hS hSp ⟨k, hk0, hkEnd, hk, hkScaffold⟩
  · apply early_contact_forces_dyadic f hinj hEdge p.reverse hp.reverse hT hTp
    refine ⟨p.length - k, by omega, by simpa using (show p.length - k < p.length by omega),
      by omega, ?_⟩
    simpa [SimpleGraph.Walk.getVert_reverse, show p.length - (p.length - k) = k by omega]
      using hkScaffold

/-- Reflect the inner pentagon and the outer rim across the same radial axis. -/
def pentagonRimReflection (axis : Fin 5) (v : Fin 20) : Fin 20 :=
  if v.val < 5 then
    ⟨(5 + axis.val - v.val) % 5, by have := Nat.mod_lt (5 + axis.val - v.val) (by decide : 0 < 5); omega⟩
  else
    ⟨5 + (15 + 3 * axis.val - (v.val - 5)) % 15,
      by have := Nat.mod_lt (15 + 3 * axis.val - (v.val - 5)) (by decide : 0 < 15); omega⟩

def fiveHexMirroredPath (i : Fin 8) (j : Fin 3) : List (Fin 20) :=
  (fiveHexContactPath ⟨7 - i.val, by omega⟩ j).map (pentagonRimReflection 0)

def fourHexMirroredPath (i : Fin 5) (j : Fin 3) : List (Fin 20) :=
  (fourHexContactPath ⟨4 - i.val, by omega⟩ j).map (pentagonRimReflection 1)

theorem five_hex_mirrored_paths (i : Fin 8) (j : Fin 3) :
    ClosesDyadic (pentagonRingEdge true) 6 ⟨9 + i.val, by have := i.isLt; omega⟩
      (j.val + 1) (fiveHexMirroredPath i j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem four_hex_mirrored_paths (i : Fin 5) (j : Fin 3) :
    ClosesDyadic (pentagonRingEdge false) 8 ⟨16 - i.val, by omega⟩
      (j.val + 1) (fourHexMirroredPath i j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- The only possible contacts in the all-hexagonal ring, with indices 5 through 19
reserved for the outer rim. -/
def FiveHexSites (t : Fin 20) : Prop := 9 ≤ t.val ∧ t.val ≤ 16

/-- The contacts remaining after removing the first outer arc. -/
def FourHexSites (t : Fin 20) : Prop := 12 ≤ t.val ∧ t.val ≤ 16

private theorem five_site_table {start : Fin 20} (paths : Fin 8 → Fin 3 → List (Fin 20))
    (hpaths : ∀ i : Fin 8, ∀ j : Fin 3,
      ClosesDyadic (pentagonRingEdge true) start ⟨9 + i.val, by have := i.isLt; omega⟩
        (j.val + 1) (paths i j)) :
    HasContactTable (pentagonRingEdge true) start FiveHexSites := by
  rintro t ⟨htlo, hthi⟩ k hk₀ hk₃
  let i : Fin 8 := ⟨t.val - 9, by omega⟩
  let j : Fin 3 := ⟨k - 1, by omega⟩
  have hit : (⟨9 + i.val, by have := i.isLt; omega⟩ : Fin 20) = t :=
    Fin.ext (by dsimp [i]; omega)
  have hjk : j.val + 1 = k := by dsimp [j]; omega
  exact ⟨paths i j, by simpa only [hit, hjk] using hpaths i j⟩

private theorem four_site_table {start : Fin 20} (paths : Fin 5 → Fin 3 → List (Fin 20))
    (hpaths : ∀ i : Fin 5, ∀ j : Fin 3,
      ClosesDyadic (pentagonRingEdge false) start ⟨16 - i.val, by omega⟩
        (j.val + 1) (paths i j)) :
    HasContactTable (pentagonRingEdge false) start FourHexSites := by
  rintro t ⟨htlo, hthi⟩ k hk₀ hk₃
  let i : Fin 5 := ⟨16 - t.val, by omega⟩
  let j : Fin 3 := ⟨k - 1, by omega⟩
  have hit : (⟨16 - i.val, by omega⟩ : Fin 20) = t :=
    Fin.ext (by dsimp [i]; omega)
  have hjk : j.val + 1 = k := by dsimp [j]; omega
  exact ⟨paths i j, by simpa only [hit, hjk] using hpaths i j⟩

private theorem no_contact_disjoint_tails {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {s t : Fin n} {edge : Fin n → Fin n → Bool} {path : List (Fin n)}
    (f : Fin n → V) (hinj : Function.Injective f) (hpath : CheckedPath edge s t path)
    (p : G.Walk (f t) (f s))
    (hnone : ¬ ∃ k, 0 < k ∧ k < p.length ∧ p.getVert k ∈ Set.range f) :
    (path.map f).tail.Disjoint p.support.tail := by
  rw [List.disjoint_left]
  intro x hxPath hxP
  obtain ⟨a, _, hax⟩ := List.mem_map.mp (List.mem_of_mem_tail hxPath)
  obtain ⟨k, hk0, hk, hkx⟩ := support_tail_index p hxP
  have hkeq : k = p.length := by
    by_contra hkne
    exact hnone ⟨k, hk0, lt_of_le_of_ne hk hkne, a, hax.trans hkx.symm⟩
  have hxStart : x = f s := by simpa [hkeq] using hkx.symm
  exact checked_tail_avoids_start f hinj hpath (hxStart ▸ hxPath)

/-- With the all-hexagonal ring realized in the ambient graph, the indicated short
semi-neighbor arc gives a dyadic cycle, even if its interior is not assumed disjoint
from the ring. The geometry of an application supplies the allowed sites. -/
theorem all_hex_short_semineighbor_forces_dyadic {V : Type*} {G : SimpleGraph V}
    (f : Fin 20 → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, pentagonRingEdge true u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f 6) (f 19)) (hp : p.IsPath)
    (hS : HasAllowedContacts f p FiveHexSites)
    (hT : HasAllowedContacts f p.reverse FiveHexSites)
    (i : Fin 4) (hlen : p.length = semiNeighborArcLengths i) : HasShortDyadicCycle G := by
  by_contra hno
  have htableS := five_site_table fiveHexMirroredPath five_hex_mirrored_paths
  have htableT := five_site_table fiveHexContactPath five_hex_contact_paths
  have hmax : p.length ≤ 7 := by
    rw [hlen]
    fin_cases i <;> decide
  have hnone : ¬ ∃ k, 0 < k ∧ k < p.length ∧ p.getVert k ∈ Set.range f :=
    fun h => hno (two_sided_contact_forces_dyadic f hinj hEdge p hp hmax htableS htableT hS hT h)
  obtain ⟨hpath, hsum⟩ := all_hex_semineighbor_paths i
  apply hno (checkedPath_closes_external f hinj hEdge p hp
    (no_contact_disjoint_tails f hinj hpath p hnone) ⟨hpath, Or.inr ?_⟩)
  simpa only [hlen] using hsum

/-- The corresponding exclusion for a sole 7- or 9-face at a four-hexagonal ring. -/
theorem four_hex_short_neighbor_forces_dyadic {V : Type*} {G : SimpleGraph V}
    (f : Fin 20 → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, pentagonRingEdge false u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f 8) (f 5)) (hp : p.IsPath)
    (hS : HasAllowedContacts f p FourHexSites)
    (hT : HasAllowedContacts f p.reverse FourHexSites)
    (i : Fin 2) (hlen : p.length = 4 + 2 * i.val) : HasShortDyadicCycle G := by
  by_contra hno
  have htableS := four_site_table fourHexMirroredPath four_hex_mirrored_paths
  have htableT := four_site_table fourHexContactPath four_hex_contact_paths
  have hmax : p.length ≤ 7 := by have := i.isLt; omega
  have hnone : ¬ ∃ k, 0 < k ∧ k < p.length ∧ p.getVert k ∈ Set.range f :=
    fun h => hno (two_sided_contact_forces_dyadic f hinj hEdge p hp hmax htableS htableT hS hT h)
  obtain ⟨hpath, hsum⟩ := four_hex_neighbor_paths i
  apply hno (checkedPath_closes_external f hinj hEdge p hp
    (no_contact_disjoint_tails f hinj hpath p hnone) ⟨hpath, Or.inr ?_⟩)
  simpa only [hlen] using hsum

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
