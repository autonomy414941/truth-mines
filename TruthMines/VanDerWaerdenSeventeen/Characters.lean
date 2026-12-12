module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LucasPrimality
public import TruthMines.VanDerWaerdenSeventeen.Windows

/-!
# Dilation of covered windows

For each modulus, two has order `p-1`. Repeated doubling therefore takes
a window of step one to a progression of any prescribed nonzero step.
Each doubling advances every label by one and leaves the slope unchanged.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

structure Generator (p : ℕ) : Prop where
  large : 2 < p
  prime : p.Prime
  full : orderOf (2 : ZMod p) = p-1

private theorem certify {p : ℕ} (hp : 2 < p) (e : (1 <<< (p-1)) % p = 1)
    (test : (p-1).primeFactorsList.all (fun q => (1 <<< ((p-1)/q)) % p != 1) = true) :
    Generator p := by
  have : Fact (1 < p) := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have val (n : ℕ) : ((2 : ZMod p)^n).val = (1 <<< n) % p := by
    rw [Nat.shiftLeft_eq, one_mul, ← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have one : (2 : ZMod p)^(p-1) = 1 := by
    apply ZMod.val_injective p
    rw [val, e, ZMod.val_one]
  have proper (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : (2 : ZMod p)^((p-1)/q) ≠ 1 := by
    intro eq
    have mem := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).2 ⟨hq, hd⟩
    have ne := List.all_eq_true.mp test q mem
    rw [← val, eq, ZMod.val_one] at ne
    contradiction
  exact ⟨hp, lucas_primality p 2 one proper,
    orderOf_eq_of_pow_and_pow_div_prime (by omega) one proper⟩

theorem binary_generator : Generator 2899861 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem cubic_generator : Generator 5557 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quartic_generator : Generator 1301 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quintic_generator : Generator 61 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

variable {p h b : ℕ} {w : ℕ → ℕ}

private theorem Generator.power (g : Generator p) (d : ZMod p) (hd : d ≠ 0) :
    ∃ n : ℕ, (2 : ZMod p)^n = d := by
  have : Fact p.Prime := ⟨g.prime⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    have := g.large
    intro e
    have v := congrArg ZMod.val e
    rw [ZMod.val_ofNat, Nat.mod_eq_of_lt this, ZMod.val_zero] at v
    contradiction
  let u := Units.mk0 (2 : ZMod p) htwo
  have top : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, (Nat.prime_iff_card_units p).mp g.prime,
      ← orderOf_injective (Units.coeHom _) Units.val_injective u]
    exact g.full
  have mem : Units.mk0 d hd ∈ Submonoid.powers u := by
    rw [mem_powers_iff_mem_zpowers, top]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff ..).mp mem
  refine ⟨n, ?_⟩
  simpa [u] using congrArg Units.val hn

/-- At every step coprime to the modulus, every starting label can be hit at
the required slope. The witness never uses residue zero. -/
theorem Windows.progression (win : Windows p h b w) (g : Generator p)
    (a d : ℕ) (hd : d % p ≠ 0) (t : ℕ) (ht : t < b) (c : ℕ) (hc : c < h) :
    ∃ i < 17, (a+i*d)%p ≠ 0 ∧ (w ((c+i*t)%h)).testBit ((a+i*d)%p) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hpos : 0 < h := by omega
  have dn : (d : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    rw [← ZMod.val_natCast, eq, ZMod.val_zero]
  obtain ⟨n, hn⟩ := g.power _ dn
  let x : ZMod p := a / (d : ZMod p)
  have hits (m j : ℕ) (hj : j < h) :
      ∃ i < 17, (w ((j+i*t)%h)).testBit (((2 : ZMod p)^m * (x+i)).val) := by
    induction m generalizing j with
    | zero =>
      obtain ⟨i, hi, hit⟩ := win.cover j hj t ht x.val x.val_lt
      refine ⟨i, hi, ?_⟩
      rw [pow_zero, one_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
      exact hit
    | succ m ih =>
      let k := (j+h-1)%h
      obtain ⟨i, hi, hit⟩ := ih k (Nat.mod_lt _ hpos)
      have next := win.double _ (Nat.mod_lt (k+i*t) hpos) _ (ZMod.val_lt _) hit
      have idx : ((k+i*t)%h+1)%h = (j+i*t)%h := by
        dsimp [k]
        rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod, ← add_assoc, show j+h-1+i*t+1 = j+i*t+h by omega,
          Nat.add_mod_right]
      rw [idx] at next
      refine ⟨i, hi, ?_⟩
      rw [pow_succ', mul_assoc, ZMod.val_mul, ZMod.val_ofNat, Nat.mod_eq_of_lt g.large]
      exact next
  obtain ⟨i, hi, hit⟩ := hits n c hc
  have e : ((2 : ZMod p)^n * (x+i)).val = (a+i*d)%p := by
    rw [hn, mul_add, mul_div_cancel₀ _ dn, mul_comm (d : ZMod p), ← Nat.cast_mul,
      ← Nat.cast_add, ZMod.val_natCast]
  rw [e] at hit
  refine ⟨i, hi, ?_, hit⟩
  intro z
  rw [z, win.unused _ (Nat.mod_lt _ hpos)] at hit
  contradiction

end TruthMines.VanDerWaerdenSeventeen
