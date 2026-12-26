module

public import TruthMines.Results.PositiveTwists.Product
public import TruthMines.Results.PositiveTwists.Mass

/-! # The conductor weight on all three rows and all primitive twists -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

instance : Fintype Test :=
  ⟨{.std, .sym, .alt}, by intro i; cases i <;> simp⟩

abbrev Idx (ℓ : Nat.Primes) := Test × Twist ℓ

abbrev UniverseRows := Test × (Σ n : ℕ+, DirichletCharacter ℂ n.val)

instance : MeasurableSpace Test := ⊤
instance : MeasurableSingletonClass Test := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance (ℓ : Nat.Primes) : MeasurableSpace (Twist ℓ) := ⊤
instance (ℓ : Nat.Primes) : MeasurableSingletonClass (Twist ℓ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {ℓ : Nat.Primes}

def Twist.decode (w : Twist ℓ) : Σ n : ℕ+, DirichletCharacter ℂ n.val :=
  ⟨⟨w.q,NeZero.pos _⟩,w.η⟩

theorem Twist.decode_injective : Function.Injective (decode (ℓ := ℓ)) := by
  rintro ⟨q,hq,x,hx,h⟩ ⟨r,hr,y,hy,k⟩ he
  obtain ⟨h₁,h₂⟩ := Sigma.mk.inj he
  have : q = r := congrArg PNat.val h₁
  subst r
  have : x = y := eq_of_heq h₂
  subst y
  rfl

instance (ℓ : Nat.Primes) : Countable (Twist ℓ) :=
  Twist.decode_injective.countable

def Twist.triv (ℓ : Nat.Primes) : Twist ℓ :=
  ⟨1, inferInstance, 1, DirichletCharacter.isPrimitive_one_level_one, Nat.coprime_one_left _⟩

theorem Twist.eq_triv (w : Twist ℓ) : w = triv ℓ ↔ w.q = 1 := by
  constructor
  · rintro rfl
    rfl
  rcases w with ⟨q,hq,χ,hχ,hc⟩
  change q = 1 → _
  rintro rfl
  have : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ
  subst χ
  rfl

def turn (i : Idx ℓ) : Idx ℓ := (i.1, i.2.dual)
def origin (ℓ : Nat.Primes) : Idx ℓ := (.std, Twist.triv ℓ)

@[simp] theorem Twist.dual_dual (w : Twist ℓ) : w.dual.dual = w := by
  apply decode_injective
  rw [decode, decode]
  exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (inv_inv w.η)⟩

theorem turn_involutive : Function.Involutive (turn (ℓ := ℓ)) := by
  intro i
  simp [turn]

theorem turn_origin (ℓ : Nat.Primes) : turn (origin ℓ) = origin ℓ := by
  exact Prod.ext rfl ((Twist.eq_triv _).mpr rfl)

def book (i : Idx ℓ) : UniverseRows := (i.1, i.2.decode)

theorem book_inj : Function.Injective (book (ℓ := ℓ)) :=
  fun _ _ he => Prod.ext (congrArg (fun a : UniverseRows => a.1) he)
    (Twist.decode_injective (congrArg (fun a : UniverseRows => a.2) he))

def rowWeight (n : ℕ) := (1 + Real.log n) * Real.exp (-4 * Real.log n)

theorem rowWeight_pos {n : ℕ} (hn : 0 < n) : 0 ≤ rowWeight n := by
  have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold rowWeight
  positivity

theorem rowWeight_est {n : ℕ} (hn : 0 < n) :
    (n.totient:ℝ) * rowWeight n ≤ (n:ℝ)^(-(2:ℝ)) := by
  have h : (0:ℝ) < n := by positivity
  have ht : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have he : 1 + Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos h]
  refine (mul_le_mul_of_nonneg_right ht (rowWeight_pos hn)).trans ?_
  rw [rowWeight, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h.le)
    (Real.exp_pos _).le).trans
  rw [Real.rpow_neg h.le, Real.rpow_two,
    show -(4:ℝ) * Real.log n = -(↑(4:ℕ) * Real.log n) by push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log h]
  exact le_of_eq (by field_simp)

def catalog (i : UniverseRows) := rowWeight i.2.1.val

theorem catalog_pos (i : UniverseRows) : 0 ≤ catalog i := rowWeight_pos i.2.1.property

theorem catalog_sum : Summable catalog := by
  refine (summable_prod_of_nonneg catalog_pos).mpr ⟨fun t => ?_, (hasSum_fintype _).summable⟩
  refine (summable_sigma_of_nonneg (fun i => catalog_pos (t,i))).mpr
    ⟨fun n => by
      let _ := Fintype.ofFinite (DirichletCharacter ℂ n.val)
      exact (hasSum_fintype _).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun w => catalog_pos (t,⟨i,w⟩)) _
    ((Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).comp_injective PNat.coe_injective)
  intro n
  simp only [catalog, tsum_const, nsmul_eq_mul, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact rowWeight_est n.property

end TruthMines.Results.PositiveTwists
