module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexNeighbors

/-!
# Dyadic cycles for an orientable cubic hexagon cellulation

When vertex rotations have orbit size three and facial rotations have orbit
size six, their implicit honeycomb quotient yields an actual cycle of length
four, eight, or sixteen. No topological covering space machinery is needed.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def ExactDartPeriod {D : Type*} (f : Equiv.Perm D) (n : ℕ) : Prop :=
  f ^ n = 1 ∧ ∀ i, 0 < i → i < n → DartFixedFree (f ^ i)

theorem exactDartPeriod_inv {D : Type*} {f : Equiv.Perm D} {n : ℕ}
    (h : ExactDartPeriod f n) : ExactDartPeriod f⁻¹ n := by
  constructor
  · have he : (f⁻¹) ^ n = (f ^ n)⁻¹ := by group
    rw [he, h.1, inv_one]
  · intro i hi hni d hd
    have he : (f⁻¹) ^ i = (f ^ i)⁻¹ := by group
    rw [he] at hd
    exact h.2 i hi hni d (by simpa using (congrArg (fun g => (f ^ i) g) hd).symm)

theorem pow_mod_three {Γ : Type*} [Group Γ] (x : Γ) (hx : x ^ (3 : ℕ) = 1) (k : ℤ) :
    x ^ (k % 3).toNat = x ^ k := by
  have hn : 0 ≤ k % 3 := Int.emod_nonneg _ (by decide)
  have hz : x ^ (3 : ℤ) = 1 := (zpow_natCast x 3).trans hx
  rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  calc
    x ^ (k % 3) = x ^ (k % 3) * (x ^ (3 : ℤ)) ^ (k / 3) := by rw [hz, one_zpow, mul_one]
    _ = x ^ (k % 3 + 3 * (k / 3)) := by rw [zpow_add, zpow_mul]
    _ = x ^ k := congrArg (fun l : ℤ => x ^ l) (by omega)

def CyclicNeighbors.toHexDartChart {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (hv : ExactDartPeriod R.next 3)
    (hf : ExactDartPeriod R.faceStep 6) : HexDartChart G := by
  let f := R.faceStep
  let s := @reverseDart V G
  have hs : s ^ (2 : ℕ) = 1 := by
    apply Equiv.ext
    intro e
    change (s ^ (2 : ℕ)) e = e
    rw [pow_two, Equiv.Perm.mul_apply]
    exact SimpleGraph.Dart.symm_symm _
  have hn : s * f⁻¹ = R.next⁻¹ := by
    have he : f = R.next * s := rfl
    rw [he]
    group
  have hreverse (e : G.Dart) : s e = e.symm := rfl
  have hsf : DartFixedFree s := by
    intro e h
    have he := congrArg (fun u : G.Dart => u.fst) h
    apply e.adj.ne
    exact he.symm
  exact
    { action := {
        r := f⁻¹
        s := s
        hr := (exactDartPeriod_inv hf).1
        hs := hs
        hn := by rw [hn]; exact (exactDartPeriod_inv hv).1
        face_free := (exactDartPeriod_inv hf).2
        edge_free := hsf
        vertex_free := by rw [hn]; exact (exactDartPeriod_inv hv).2 }
      anchor := d
      reverse_eq := hreverse
      tail_step := by
        intro e
        change ((s * f⁻¹) e).fst = _
        rw [hn]
        simpa using (R.preservesTail (R.next⁻¹ e)).symm
      tail_orbit := by
        intro e g heg
        obtain ⟨k, hk⟩ := R.orbitOnTail e g heg
        let l := ((-k) % 3).toNat
        have hl : l < 3 := by
          dsimp [l]
          have hge : 0 ≤ -k % 3 := Int.emod_nonneg _ (by decide)
          have hlt : -k % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
          omega
        refine ⟨⟨l, hl⟩, ?_⟩
        change ((s * f⁻¹) ^ l) e = g
        rw [hn, pow_mod_three _ (exactDartPeriod_inv hv).1 (-k)]
        have he : (R.next⁻¹) ^ (-k) = R.next ^ k := by group
        rwa [he] }

theorem CyclicNeighbors.has_short_dyadic_of_cubic_hexagons {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (hv : ExactDartPeriod R.next 3)
    (hf : ExactDartPeriod R.faceStep 6) : HasShortDyadicCycle G :=
  (R.toHexDartChart d hv hf).has_short_dyadic_cycle

theorem perm_pow_apply_eq_iterate {D : Type*} (f : Equiv.Perm D) (k : ℕ) (d : D) :
    (f ^ k) d = (⇑f)^[k] d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ih]

theorem exactDartPeriod_of_minimalPeriod {D : Type*} {f : Equiv.Perm D} {n : ℕ}
    (h : ∀ d, Function.minimalPeriod (⇑f) d = n) : ExactDartPeriod f n := by
  constructor
  · apply Equiv.ext
    intro d
    change (f ^ n) d = d
    rw [perm_pow_apply_eq_iterate, ← h d]
    exact Function.iterate_minimalPeriod
  · intro i hi hni d hd
    have he : Function.IsPeriodicPt (⇑f) i d := by
      change (⇑f)^[i] d = d
      rwa [← perm_pow_apply_eq_iterate]
    have hp := he.minimalPeriod_le hi
    rw [h d] at hp
    omega

theorem CyclicNeighbors.has_short_dyadic_of_cubic_hexagon_orbits {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart)
    (hv : ∀ e, Function.minimalPeriod (⇑R.next) e = 3)
    (hf : ∀ e, Function.minimalPeriod (⇑R.faceStep) e = 6) : HasShortDyadicCycle G :=
  R.has_short_dyadic_of_cubic_hexagons d (exactDartPeriod_of_minimalPeriod hv)
    (exactDartPeriod_of_minimalPeriod hf)

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
