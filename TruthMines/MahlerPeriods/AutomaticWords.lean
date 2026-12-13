module

public import TruthMines.MahlerPeriods.LinearComplexity
import Mathlib.Data.Nat.Log

/-!
# Automatic digit sequences

Use the finite-kernel definition. For an aligned block of length
q^k it suffices to know one evaluation of every element of the
kernel. Every length-n factor lies in two adjacent aligned blocks
of the next larger length.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Set

variable {b q n k : ℕ} {x : ℝ} {d : ℕ → ℤ}

/-- The q-kernel of a sequence, including the sequence itself. -/
def kernel (q : ℕ) (d : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {f | ∃ k r : ℕ, r < q ^ k ∧ ∀ i, f i = d (q ^ k * i + r)}

def IsAutomatic (q : ℕ) (d : ℕ → ℤ) : Prop := (kernel q d).Finite

private def record (q : ℕ) (hb : 1 < b) (x : ℝ) (i : ℕ)
    (f : kernel q (digit b x)) : Fin b :=
  ⟨(f.val i).toNat, by
    obtain ⟨k, r, -, he⟩ := f.property
    rw [he i]
    exact (digitFin hb x _).isLt⟩

private theorem read_record (hb : 1 < b) {i j r : ℕ}
    (h : record q hb x i = record q hb x j) (hr : r < q ^ k) :
    digit b x (q ^ k * i + r) = digit b x (q ^ k * j + r) := by
  let f : kernel q (digit b x) := ⟨fun a => digit b x (q ^ k * a + r), k, r, hr, fun _ => rfl⟩
  have he := congrArg (fun z : Fin b => (z.val : ℤ)) (congrFun h f)
  exact (digitFin_eq hb x _).symm.trans (he.trans (digitFin_eq hb x _))

private theorem aligned (hb : 1 < b) {i j : ℕ} (hn : n ≤ q ^ k)
    (hr : i % q ^ k = j % q ^ k) (h₀ : record q hb x (i / q ^ k) = record q hb x (j / q ^ k))
    (h₁ : record q hb x (i / q ^ k + 1) = record q hb x (j / q ^ k + 1)) :
    block (digit b x) n i = block (digit b x) n j := by
  funext r
  let t := q ^ k
  have ht : 0 < t := r.val.zero_le.trans_lt (r.isLt.trans_le hn)
  have im := Nat.mod_lt i ht
  have idiv := Nat.div_add_mod i t
  have jdiv := Nat.div_add_mod j t
  change i % t = j % t at hr
  change n ≤ t at hn
  by_cases hs : i % t + r.val < t
  · have he := read_record (k := k) hb h₀ hs
    change digit b x (t * (i / t) + _) = digit b x (t * (j / t) + _) at he
    unfold block
    convert he using 2 <;> omega
  · have he := read_record (k := k) hb h₁ (show i % t + r.val - t < t by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at he
    change digit b x (t * (i / t) + t + _) = digit b x (t * (j / t) + t + _) at he
    unfold block
    convert he using 2 <;> omega

private theorem aligned_count (hb : 1 < b) (h : IsAutomatic q (digit b x))
    (hn : n ≤ q ^ k) (ht : 0 < q ^ k) :
    complexity b x n ≤ q ^ k * (b ^ (kernel q (digit b x)).ncard) ^ 2 := by
  let E := kernel q (digit b x)
  have : Finite E := h.to_subtype
  let key (i : ℕ) : Fin (q ^ k) × (E → Fin b) × (E → Fin b) :=
    (⟨_, Nat.mod_lt i ht⟩, record q hb x (i / q ^ k), record q hb x (i / q ^ k + 1))
  have hf : (block (digit b x) n).FactorsThrough key := by
    intro i j hij
    exact aligned hb hn (congrArg (fun a => a.1.val) hij)
      (congrArg (fun a => a.2.1) hij) (congrArg (fun a => a.2.2) hij)
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hf
  unfold complexity words
  rw [hg, range_comp]
  apply le_trans Set.ncard_image_le
  apply (Set.ncard_le_card _).trans
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq,
    sq]

/-- An explicit bound depending only on the two bases and the size
of the kernel. The input base q can differ from the digit base b. -/
theorem IsAutomatic.linearBound (h : IsAutomatic q (digit b x)) (hq : 1 < q) (hb : 1 < b) :
    LinearBound b x (q * (b ^ (kernel q (digit b x)).ncard) ^ 2) := by
  intro n hn
  have hl := Nat.lt_pow_succ_log_self hq n
  apply (aligned_count hb h hl.le (hn.trans hl)).trans
  rw [pow_succ', mul_right_comm q _ n]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))

end TruthMines.MahlerPeriods.Digits
