module

public import TruthMines.IdealOscillation.Model
public import TruthMines.StanleyPowers.Finite

/-!
# Disjoint regions for the odd-power construction

Widen each exceptional slice by freeing three scalar coordinates,
keeping only v fixed. The two families of widened slices have
opposite parities of v.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Slot StanleyPowers

def regionA (k : ℕ) := {x : Scalars |
  4*k ≤ x u + x v ∧ x v ≤ 4*k ∧ x v % 2 = 1 ∧ 2*k ≤ x a}

def regionB (k : ℕ) := {x : Scalars |
  4*k ≤ x u + x v ∧ k ≤ x v ∧ x v ≤ 3*k ∧ x v % 2 = 0 ∧ 2*k ≤ x b}

def rest (k : ℕ) := {x : Scalars | quota k x ∧ x ∉ regionA k ∧ x ∉ regionB k}

def flexA (k : ℕ) := {x : Scalars | x ∈ regionA k ∧ ¬needA k x}
def flexB (k : ℕ) := {x : Scalars | x ∈ regionB k ∧ ¬needB k x}

variable {k : ℕ} {x : Scalars}

theorem quotaA (h : x ∈ regionA k) : quota k x := by
  obtain ⟨_,_,_,_⟩ := h
  unfold quota
  omega

theorem quotaB (h : x ∈ regionB k) : quota k x := by
  obtain ⟨_,_,_,_,_⟩ := h
  unfold quota
  omega

theorem disjointAB (ha : x ∈ regionA k) (hb : x ∈ regionB k) : False := by
  have := ha.2.2.1
  have := hb.2.2.2.1
  omega

theorem needA_region (h : quota k x) (he : needA k x) : x ∈ regionA k := by
  simp only [quota,needA,regionA,Set.mem_ofPred] at *
  omega

theorem needB_region (hk : k%2 = 1) (h : quota k x) (he : needB k x) : x ∈ regionB k := by
  simp only [quota,needB,regionB,Set.mem_ofPred] at *
  omega

def cap (k : ℕ) := 4*k+1

theorem clamp_quota (k : ℕ) (x : Scalars) : quota k (clamp (cap k) x) ↔ quota k x := by
  simp only [quota,clamp,cap]
  omega

theorem clamp_needA (k : ℕ) (x : Scalars) : needA k (clamp (cap k) x) ↔ needA k x := by
  simp only [needA,clamp,cap]
  omega

theorem clamp_needB (k : ℕ) (x : Scalars) : needB k (clamp (cap k) x) ↔ needB k x := by
  simp only [needB,clamp,cap]
  omega

private theorem clamp_regionA (k : ℕ) (x : Scalars) :
    clamp (cap k) x ∈ regionA k ↔ x ∈ regionA k := by
  simp only [regionA,Set.mem_ofPred,clamp,cap]
  omega

private theorem clamp_regionB (k : ℕ) (x : Scalars) :
    clamp (cap k) x ∈ regionB k ↔ x ∈ regionB k := by
  simp only [regionB,Set.mem_ofPred,clamp,cap]
  omega

private theorem deep_zero {S : Set Scalars} (M : ℕ) (h : ∀ x, clamp M x ∈ S ↔ x ∈ S) :
    Deep S 0 := by
  obtain ⟨P,hp⟩ := finite_spaces h
  exact ⟨P,hp,fun _ _ => Nat.zero_le _⟩

theorem rest_zero (k : ℕ) : Deep (rest k) 0 :=
  deep_zero (cap k) fun x => by
    simp only [rest, Set.mem_ofPred,clamp_quota,clamp_regionA,clamp_regionB]

theorem flexA_zero (k : ℕ) : Deep (flexA k) 0 :=
  deep_zero (cap k) fun x => by simp only [flexA, Set.mem_ofPred,clamp_needA,clamp_regionA]

theorem flexB_zero (k : ℕ) : Deep (flexB k) 0 :=
  deep_zero (cap k) fun x => by simp only [flexB, Set.mem_ofPred,clamp_needB,clamp_regionB]

end TruthMines.IdealOscillation
