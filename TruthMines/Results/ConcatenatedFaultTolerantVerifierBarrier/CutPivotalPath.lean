module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatShorBridge

/-! The deterministic pivot-path implication is independent of the stochastic
circuit analysis. A leaf can affect the recursive coset sign only if its two
repetition siblings disagree at every ancestor. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

/-- A path through 9-child Shor encoding rectangles, with the two digits
distinguishing the parity row and repetition position. -/
inductive ShorLeaf : ℕ → Type
  | zero : ShorLeaf 0
  | succ {r : ℕ} (a b : Fin 3) (tail : ShorLeaf r) : ShorLeaf (r + 1)

def ShorLeaf.index : {r : ℕ} → ShorLeaf r → Fin (9 ^ r)
  | _, .zero => ⟨0, Nat.one_pos⟩
  | r + 1, .succ a b t =>
    ⟨(3 * a.1 + b.1) * 9 ^ r + t.index.1, by
      have ha := a.2
      have hb := b.2
      have hi := t.index.2
      have hp : 0 < 9 ^ r := Nat.pos_of_ne_zero (by positivity)
      rw [Nat.pow_succ]
      nlinarith⟩

private theorem subIndex_inj {r : ℕ} {a b c d : Fin 3} {i j : Fin (9 ^ r)}
    (h : (3 * a.1 + b.1) * 9 ^ r + i.1 =
      (3 * c.1 + d.1) * 9 ^ r + j.1) : a = c ∧ b = d ∧ i = j := by
  have hn : 0 < 9 ^ r := by positivity
  have div1 : ((3 * a.1 + b.1) * 9 ^ r + i.1) / 9 ^ r = 3 * a.1 + b.1 := by
    rw [Nat.add_comm ((3 * a.1 + b.1) * 9 ^ r) i.1,
      Nat.mul_comm (3 * a.1 + b.1) (9 ^ r), Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have div2 : ((3 * c.1 + d.1) * 9 ^ r + j.1) / 9 ^ r = 3 * c.1 + d.1 := by
    rw [Nat.add_comm ((3 * c.1 + d.1) * 9 ^ r) j.1,
      Nat.mul_comm (3 * c.1 + d.1) (9 ^ r), Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hq : 3 * a.1 + b.1 = 3 * c.1 + d.1 := by
    rw [← div1, ← div2, h]
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  refine ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext ?_⟩
  rw [hq] at h
  omega

/-- Every physical data index has its actual recursive row/repetition path. -/
theorem ShorLeaf.index_surjective (r : ℕ) :
    Function.Surjective (fun t : ShorLeaf r => t.index) := by
  induction r with
  | zero =>
    intro i
    refine ⟨.zero, Fin.ext ?_⟩
    change 0 = i.1
    have hi : i.1 < 1 := i.2
    omega
  | succ r ih =>
    intro i
    have he : 9 ^ (r + 1) = 9 * 9 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    let i' : Fin (9 * 9 ^ r) := Fin.cast he i
    obtain ⟨⟨q,j⟩, hq⟩ :=
      (finProdFinEquiv : Fin 9 × Fin (9 ^ r) ≃ Fin (9 * 9 ^ r)).surjective i'
    obtain ⟨⟨a,b⟩, hab⟩ :=
      (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).surjective q
    obtain ⟨t, ht⟩ := ih j
    refine ⟨.succ a b t, Fin.ext ?_⟩
    have hq' := congrArg Fin.val hq
    have hab' := congrArg Fin.val hab
    change j.1 + 9 ^ r * q.1 = i.1 at hq'
    change b.1 + 3 * a.1 = q.1 at hab'
    change (3 * a.1 + b.1) * 9 ^ r + t.index.1 = i.1
    change t.index = j at ht
    rw [ht, ← hq', ← hab']
    ring

private theorem maj3_pair01 (a b : Fin 2) : maj3 a a b = a := by
  fin_cases a <;> fin_cases b <;> decide
private theorem maj3_pair02 (a b : Fin 2) : maj3 a b a = a := by
  fin_cases a <;> fin_cases b <;> decide
private theorem maj3_pair12 (a b : Fin 2) : maj3 b a a = a := by
  fin_cases a <;> fin_cases b <;> decide

/-- The only way a majority output can change when one input changes is
when its two unchanged inputs disagree. -/
theorem maj3_pivotal (b : Fin 3) (x y : Fin 3 → Fin 2)
    (hoff : ∀ j, j ≠ b → x j = y j)
    (h : maj3 (x 0) (x 1) (x 2) ≠ maj3 (y 0) (y 1) (y 2)) :
    x b ≠ y b ∧
    ∃ j k : Fin 3, j ≠ b ∧ k ≠ b ∧ j ≠ k ∧ x j ≠ x k := by
  refine ⟨?_, ?_⟩
  · intro hb
    have he : x = y := by
      funext j
      by_cases hj : j = b
      · simpa [hj] using hb
      · exact hoff j hj
    exact h (by rw [he])
  · fin_cases b
    · refine ⟨1, 2, by decide, by decide, by decide, ?_⟩
      intro he
      apply h
      rw [← hoff 1 (by decide), ← hoff 2 (by decide), he,
        maj3_pair12, maj3_pair12]
    · refine ⟨0, 2, by decide, by decide, by decide, ?_⟩
      intro he
      apply h
      rw [← hoff 0 (by decide), ← hoff 2 (by decide), he,
        maj3_pair02, maj3_pair02]
    · refine ⟨0, 1, by decide, by decide, by decide, ?_⟩
      intro he
      apply h
      rw [← hoff 0 (by decide), ← hoff 1 (by decide), he,
        maj3_pair01, maj3_pair01]

/-- At each path ancestor, the two off-path children in its row must
decode to distinct values. -/
def ShorLeaf.pivotalPath : {r : ℕ} → ShorLeaf r → Qubits (Fin (9 ^ r)) → Prop
  | _, .zero, _ => True
  | r + 1, .succ a b t, x =>
    (∃ j k : Fin 3, j ≠ b ∧ k ≠ b ∧ j ≠ k ∧
      concatShorSign r (concatSubBlock x a j) ≠
        concatShorSign r (concatSubBlock x a k)) ∧
      t.pivotalPath (concatSubBlock x a b)

/-- A change in the decoded Shor sign forces all ancestor pivots on
the single affected path, with no assumption on total fault weight. -/
theorem ShorLeaf.pivotalPath_of_sign_ne {r : ℕ} (t : ShorLeaf r)
    (x y : Qubits (Fin (9 ^ r)))
    (hoff : ∀ i, i ≠ t.index → x i = y i)
    (h : concatShorSign r x ≠ concatShorSign r y) :
    t.pivotalPath x := by
  induction t with
  | zero => trivial
  | @succ r a b t ih =>
    have hs : ∀ c d : Fin 3, (c ≠ a ∨ d ≠ b) →
        concatSubBlock x c d = concatSubBlock y c d := by
      intro c d hcd
      funext j
      apply hoff
      intro he
      have hv := congrArg Fin.val he
      have hj := subIndex_inj hv
      exact hcd.elim (fun hc => hc hj.1) (fun hd => hd hj.2.1)
    have hrow (c : Fin 3) (hc : c ≠ a) :
        maj3 (concatShorSign r (concatSubBlock x c 0))
          (concatShorSign r (concatSubBlock x c 1))
          (concatShorSign r (concatSubBlock x c 2)) =
        maj3 (concatShorSign r (concatSubBlock y c 0))
          (concatShorSign r (concatSubBlock y c 1))
          (concatShorSign r (concatSubBlock y c 2)) := by
      rw [hs c 0 (Or.inl hc), hs c 1 (Or.inl hc), hs c 2 (Or.inl hc)]
    have hr : maj3 (concatShorSign r (concatSubBlock x a 0))
          (concatShorSign r (concatSubBlock x a 1))
          (concatShorSign r (concatSubBlock x a 2)) ≠
        maj3 (concatShorSign r (concatSubBlock y a 0))
          (concatShorSign r (concatSubBlock y a 1))
          (concatShorSign r (concatSubBlock y a 2)) := by
      intro he
      apply h
      rw [concatShorSign, concatShorSign]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c = a
      · subst c; exact he
      · exact hrow c hc
    have hpiv := maj3_pivotal b
      (fun j => concatShorSign r (concatSubBlock x a j))
      (fun j => concatShorSign r (concatSubBlock y a j))
      (fun j hj => by rw [hs a j (Or.inr hj)]) hr
    constructor
    · exact hpiv.2
    · apply ih (concatSubBlock x a b) (concatSubBlock y a b) _ hpiv.1
      intro i hi
      apply hoff
      intro he
      exact hi (subIndex_inj (congrArg Fin.val he)).2.2

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
