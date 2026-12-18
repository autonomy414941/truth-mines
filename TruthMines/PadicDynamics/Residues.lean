module

public import TruthMines.PadicDynamics.EscapeTime
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Affine maps by residue class

Each residue j mod p selects one branch (aⱼz + bⱼ)/p. Coprimality
of aⱼ to p gives exactly one preimage in the j-th residue class
for every p-adic integer. We use the least nonnegative representatives
of the residues as symbols.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.Combinatorics.Words Filter BetaExpansions

structure ResidueMap (p : ℕ) [Fact p.Prime] where
  a : ZMod p → ℤ
  b : ZMod p → ℤ
  unit : ∀ j, IsCoprime (a j) (p : ℤ)
  zero : ∀ j, (a j : ZMod p) * j + b j = 0

namespace ResidueMap

variable {p : ℕ} [hp : Fact p.Prime] (T : ResidueMap p)

open PadicInt

theorem divides (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ T.a (toZMod x) * x + T.b (toZMod x) := by
  rw [← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod,RingHom.mem_ker]
  rw [map_add,map_mul,map_intCast,map_intCast]
  exact T.zero _

/-- The forward map, by exact division in the p-adic integers. -/
def step (x : ℤ_[p]) : ℤ_[p] := (T.divides x).choose

theorem eq_step (x : ℤ_[p]) :
    (p : ℤ_[p]) * T.step x = T.a (toZMod x) * x + T.b (toZMod x) :=
  (T.divides x).choose_spec.symm

theorem decode {x y : ℤ_[p]} {j : ZMod p}
    (h : (p : ℤ_[p]) * y = T.a j * x + T.b j) :
    toZMod x = j ∧ T.step x = y := by
  have he := congrArg toZMod h
  rw [map_mul,map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,
    map_intCast,map_intCast] at he
  have hn : (T.a j : ZMod p) ≠ 0 := by
    intro hz
    exact (Nat.prime_iff_prime_int.mp hp.out).not_isUnit
      ((T.unit j).symm.isUnit_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  have hj : toZMod x = j := mul_left_cancel₀ hn (add_right_cancel
    (he.symm.trans (T.zero j).symm))
  refine ⟨hj,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) ?_⟩
  rw [T.eq_step,hj,h]

def symbols (x : ℤ_[p]) (i : ℕ) : ℤ := (toZMod (T.step^[i] x)).val

theorem affine (x : ℤ_[p]) :
    AffineOrbit p (fun j => T.a j) (fun j => T.b j) (T.symbols x)
      (fun i => (T.step^[i] x : ℚ_[p])) := by
  refine ⟨?_,fun i => ?_,fun i => (T.step^[i] x).2,fun i => T.unit _,fun i j he => ?_⟩
  · exact (Set.finite_range (fun j : ZMod p => (j.val : ℤ))).subset
      (by rintro _ ⟨i,rfl⟩; exact ⟨toZMod (T.step^[i] x),rfl⟩)
  · simp only [symbols,Int.cast_natCast,ZMod.natCast_zmod_val, Function.iterate_succ_apply']
    simpa only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_intCast,PadicInt.coe_natCast]
      using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (T.eq_step (T.step^[i] x))
  · unfold symbols
    rw [PadicInt.ext he]

theorem complexity {x : ℤ_[p]} (ha : IsAlgebraic ℚ (x : ℚ_[p]))
    (hn : ¬ HasPeriodicTail (T.symbols x)) :
    Tendsto (fun n : ℕ => (words (T.symbols x) n : ℝ) / n) atTop atTop :=
  (T.affine x).complexity ha hn

end ResidueMap
end TruthMines.PadicDynamics
