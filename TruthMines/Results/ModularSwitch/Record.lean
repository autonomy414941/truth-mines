module

public import TruthMines.Results.ModularSwitch.Frequency

/-!
# All functions of the record share a single frequency list
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

open scoped Pointwise

variable {K ι : Type} [Field K] {m N s r b : ℕ} [NeZero m] {ζ : K}

/-- The sum is a sum of sets, choosing one frequency from each entry. -/
def recordSet [Fintype ι] (B : ι → Bank N s m) (L : ℕ) : Finset (Freq N m) :=
  ∑ i, entrySet (B i) L

theorem record_card [Fintype ι] (B : ι → Bank N s m) (L : ℕ) :
    (recordSet B L).card ≤ (1+s*m)^((L-1) * Fintype.card ι) := by
  classical
  suffices h : ∀ S : Finset ι, (∑ i ∈ S, entrySet (B i) L).card ≤
      (1+s*m)^((L-1)*S.card) by
    simpa only [recordSet, card_univ] using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.mul_succ, pow_add, mul_comm (_^_)]
    exact card_add_le.trans
      (Nat.mul_le_mul (card_nsmul_le.trans (Nat.pow_le_pow_left (basic_card (B i)) _)) ih)

theorem list_prod (h : IsPrimitiveRoot ζ m) {T : ι → Finset (Freq N m)}
    {f : ι → Point N → K} (hf : ∀ i, InList (wave ζ) (T i) (f i)) (S : Finset ι) :
    InList (wave ζ) (∑ i ∈ S, T i) (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : wave ζ (0 : Freq N m) = fun _ => 1 := funext (wave_zero ζ)
    simpa only [prod_empty, sum_empty, h0] using (InList.gen (a := wave ζ) (S := (0 : Finset (Freq N m))) 0
      (mem_zero.mpr rfl))
  | @insert i S hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact list_mul h (hf i) ih

theorem record_table [Fintype ι] [Fact r.Prime] [CharP K r]
    (h : IsPrimitiveRoot ζ m) (hm : (m:K) ≠ 0)
    (B : ι → Bank N s m) (F : (ι → ZMod (r^b)) → K) :
    InList (wave ζ) (recordSet B (r^b)) (fun x => F (record (r^b) B x)) := by
  classical
  let G (w : ι → ZMod (r^b)) (i : ι) (x : Point N) : K :=
    if record (r^b) B x i = w i then 1 else 0
  have hg (w : ι → ZMod (r^b)) (i : ι) :
      InList (wave ζ) (entrySet (B i) (r^b)) (G w i) :=
    entry_table h hm (B i) (fun u => if u = w i then 1 else 0)
  have he (w : ι → ZMod (r^b)) (x : Point N) :
      ∏ i, G w i x = if record (r^b) B x = w then 1 else 0 := by
    simp only [G, prod_boole, mem_univ, forall_const, funext_iff]
  have ht := InList.sum (s := univ) (fun w _ =>
    InList.scale (F w) (list_prod h (hg w) univ))
  simpa only [recordSet, he, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq] using ht


end TruthMines.Results.ModularSwitch
