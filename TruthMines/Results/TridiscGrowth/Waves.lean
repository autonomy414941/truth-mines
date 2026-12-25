module

public import TruthMines.Results.TridiscGrowth.Frequencies
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Finite trigonometric sums

We keep summands in a list until the end. This lets us keep track of the
singleton coefficients in each matrix product without collecting like terms.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Classical

namespace TruthMines.Results.TridiscGrowth

abbrev Wave (m : ℕ) := List (Code m × ℂ)
abbrev Z := Axis → ℂ
def OnTorus (z : Z) := ∀ a, ‖z a‖ = 1

variable {m : ℕ} {S T U : Set (Leaf m)} {σ τ : Signs}
  {F G : Wave m} {b : Axis} {z : Z}

def character (z : Z) (x : Code m) : ℂ := ∏ a, z a ^ freq x a

lemma OnTorus.ne (hz : OnTorus z) (a : Axis) : z a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hz a]; exact one_ne_zero)

lemma character_norm (hz : OnTorus z) (x : Code m) : ‖character z x‖ = 1 := by
  simp [character, norm_prod, norm_zpow, hz _]

lemma character_add (hz : OnTorus z) (x y : Code m) :
    character z (x + y) = character z x * character z y := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by rw [freq_add, zpow_add₀ (hz.ne a)]

lemma character_neg (hz : OnTorus z) (x : Code m) :
    character z (-x) = conj (character z x) := by
  rw [← Complex.inv_eq_conj (character_norm hz x)]
  simp [character, freq_neg, zpow_neg, Finset.prod_inv_distrib]

def value (F : Wave m) (z : Z) : ℂ := (F.map fun p => p.2 * character z p.1).sum
def mass (F : Wave m) : ℂ := (F.map fun p => if IsAtom p.1 then p.2 else 0).sum

def scale (c : ℂ) (F : Wave m) : Wave m := F.map fun p => (p.1, c * p.2)
def adj (F : Wave m) : Wave m := F.map fun p => (-p.1, conj p.2)
def times (F G : Wave m) : Wave m :=
  F.flatMap fun p => G.map fun q => (p.1 + q.1, p.2 * q.2)

@[simp] lemma value_append (F G : Wave m) (z : Z) :
    value (F ++ G) z = value F z + value G z := by simp [value]

@[simp] lemma mass_append (F G : Wave m) :
    mass (F ++ G) = mass F + mass G := by simp [mass]

@[simp] lemma value_scale (c : ℂ) (F : Wave m) (z : Z) :
    value (scale c F) z = c * value F z := by
  simp [value, scale, List.map_map, ← List.sum_map_mul_left, Function.comp_def, mul_assoc]

@[simp] lemma mass_scale (c : ℂ) (F : Wave m) : mass (scale c F) = c * mass F := by
  simp [mass, scale, List.map_map, ← List.sum_map_mul_left, Function.comp_def, mul_ite]

lemma value_adj (hz : OnTorus z) (F : Wave m) : value (adj F) z = conj (value F z) := by
  simp [adj, value, List.map_map, Function.comp_def, character_neg hz, map_list_sum]

lemma value_times (hz : OnTorus z) (F G : Wave m) :
    value (times F G) z = value F z * value G z := by
  induction F with
  | nil => simp [times, value]
  | cons p F ih =>
    change value ((G.map fun q => (p.1 + q.1, p.2 * q.2)) ++ times F G) z = _
    rw [value_append, ih]
    have hr : value (p :: F) z = p.2 * character z p.1 + value F z := rfl
    rw [hr, add_mul]
    congr 1
    unfold value
    rw [← List.sum_map_mul_left, List.map_map]
    congr 2
    funext q
    simp only [Function.comp_apply, character_add hz]
    ring

def Supported (S : Set (Leaf m)) (σ : Signs) (F : Wave m) : Prop :=
  ∀ p ∈ F, Fits S σ p.1

lemma Supported.weaken (hF : Supported S σ F) (h : S ⊆ U) : Supported U σ F :=
  fun p hp => (hF p hp).weaken h

lemma Supported.scale (hF : Supported S σ F) (c : ℂ) :
    Supported S σ (scale c F) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hF q hq

lemma Supported.adj (hF : Supported S σ F) : Supported S (-σ) (adj F) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (hF q hq).neg

lemma Supported.append (hF : Supported S σ F) (hG : Supported S σ G) :
    Supported S σ (F ++ G) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hF p) (hG p)

lemma mem_times {p : Code m × ℂ} (h : p ∈ times F G) :
    ∃ q ∈ F, ∃ r ∈ G, p.1 = q.1 + r.1 := by
  obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
  exact ⟨q, hq, r, hr, rfl⟩

lemma Split.times_support (s : Split b S T U) (hF : Supported S σ F) (hG : Supported T τ G) :
    Supported U (fun a => if b = a then σ a else τ a) (times F G) := by
  intro p hp
  obtain ⟨q, hq, r, hr, he⟩ := mem_times hp
  rw [he]
  exact s.merge (hF q hq) (hG r hr)

lemma Split.times_mass (s : Split b S T U) (hF : Supported S σ F) (hG : Supported T τ G) :
    mass (times F G) = 0 := by
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨q, hq, r, hr, he⟩ := mem_times hp
  exact ite_eq_right (he.symm ▸ s.no_atom (hF q hq) (hG r hr))

end TruthMines.Results.TridiscGrowth
