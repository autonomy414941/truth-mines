module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LucasPrimality
public import TruthMines.VanDerWaerdenSeventeen.Windows

/-!
# Dilation of covered windows

For each modulus, the chosen generator has order `p-1`. Its powers take
a window of step one to a progression of any prescribed nonzero step.
Each multiplication by the generator advances every label by one and leaves the slope unchanged.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

structure Generator (p : ℕ) (u : ℕ := 2) : Prop where
  pos : 0 < u
  large : u < p
  prime : p.Prime
  full : orderOf (u : ZMod p) = p-1

theorem certify {p u : ℕ} (hp : 0 < u ∧ u < p) (e : u^(p-1) % p = 1)
    (test : (p-1).primeFactorsList.all (fun q => u^((p-1)/q) % p != 1) = true) :
    Generator p u := by
  have : Fact (1 < p) := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have val (n : ℕ) : ((u : ZMod p)^n).val = u^n % p := by
    rw [← ZMod.val_natCast, Nat.cast_pow]
  have one : (u : ZMod p)^(p-1) = 1 := by
    apply ZMod.val_injective p
    rw [val, e, ZMod.val_one]
  have proper (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : (u : ZMod p)^((p-1)/q) ≠ 1 := by
    intro eq
    have mem := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).2 ⟨hq, hd⟩
    have ne := List.all_eq_true.mp test q mem
    rw [← val, eq, ZMod.val_one] at ne
    contradiction
  exact ⟨hp.1, hp.2, lucas_primality p (u : ZMod p) one proper,
    orderOf_eq_of_pow_and_pow_div_prime (by omega) one proper⟩

theorem binary_generator : Generator 2899861 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem cubic_generator : Generator 5557 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quartic_generator : Generator 1301 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quintic_generator : Generator 61 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

variable {p h b k u : ℕ} {w : ℕ → ℕ}

private theorem Generator.power (g : Generator p u) (d : ZMod p) (hd : d ≠ 0) :
    ∃ n : ℕ, (u : ZMod p)^n = d := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hne : (u : ZMod p) ≠ 0 := by
    have := g.large
    intro e
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt this, ZMod.val_zero] at v
    exact g.pos.ne' v
  let unit := Units.mk0 (u : ZMod p) hne
  have top : Subgroup.zpowers unit = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, (Nat.prime_iff_card_units p).mp g.prime,
      ← orderOf_injective (Units.coeHom _) Units.val_injective unit]
    exact g.full
  have mem : Units.mk0 d hd ∈ Submonoid.powers unit := by
    rw [mem_powers_iff_mem_zpowers, top]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff ..).mp mem
  refine ⟨n, ?_⟩
  simpa [unit] using congrArg Units.val hn

/-- At every step coprime to the modulus, every starting label can be hit at
the required slope. The witness never uses residue zero. -/
theorem Windows.progression (win : Windows p h b w k u) (g : Generator p u)
    (a d : ℕ) (hd : d % p ≠ 0) (t : ℕ) (ht : t < b) (c : ℕ) (hc : c < h) :
    ∃ i < k, (a+i*d)%p ≠ 0 ∧ (w ((c+i*t)%h)).testBit ((a+i*d)%p) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hpos : 0 < h := by omega
  have dn : (d : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    rw [← ZMod.val_natCast, eq, ZMod.val_zero]
  obtain ⟨n, hn⟩ := g.power _ dn
  let x : ZMod p := a / (d : ZMod p)
  have hits (m j : ℕ) (hj : j < h) :
      ∃ i < k, (w ((j+i*t)%h)).testBit (((u : ZMod p)^m * (x+i)).val) := by
    induction m generalizing j with
    | zero =>
      obtain ⟨i, hi, hit⟩ := win.cover j hj t ht x.val x.val_lt
      refine ⟨i, hi, ?_⟩
      rw [pow_zero, one_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
      exact hit
    | succ m ih =>
      let prev := (j+h-1)%h
      obtain ⟨i, hi, hit⟩ := ih prev (Nat.mod_lt _ hpos)
      have next := win.dilate _ (Nat.mod_lt (prev+i*t) hpos) _ (ZMod.val_lt _) hit
      have idx : ((prev+i*t)%h+1)%h = (j+i*t)%h := by
        dsimp [prev]
        rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod, ← add_assoc,
          show j+h-1+i*t+1 = j+i*t+h by omega, Nat.add_mod_right]
      rw [idx] at next
      refine ⟨i, hi, ?_⟩
      rw [pow_succ', mul_assoc, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt g.large]
      exact next
  obtain ⟨i, hi, hit⟩ := hits n c hc
  have e : ((u : ZMod p)^n * (x+i)).val = (a+i*d)%p := by
    rw [hn, mul_add, mul_div_cancel₀ _ dn, mul_comm (d : ZMod p), ← Nat.cast_mul,
      ← Nat.cast_add, ZMod.val_natCast]
  rw [e] at hit
  refine ⟨i, hi, ?_, hit⟩
  intro z
  rw [z, win.unused _ (Nat.mod_lt _ hpos)] at hit
  contradiction

end TruthMines.VanDerWaerdenSeventeen
