module

public import TruthMines.Results.DigitIndependence.Weights

/-!
# Reading any prescribed marked prefix

Keep the right endpoint fixed while moving the cursor from the origin.
Every power that occurs after rescaling is nonnegative, including in
the last short step. No bound on the number of marks is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words BetaExpansions

variable {a : ℕ}

private theorem align (ha : 1 < a) {i j : ℕ} (h : i ≤ j) :
    (a:ℚ)⁻¹ ^ i * (a:ℚ)^j = (a:ℚ)^(j-i) := by
  have hn : (a:ℚ)^i ≠ 0 := by positivity
  conv_lhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
  rw [← mul_assoc,inv_pow,inv_mul_cancel₀ hn,one_mul]

/-- Prefix through i, expressed in units of the j-th digit. -/
def scaled (a : ℕ) (x : ℝ) (i j : ℕ → ℕ) (n : ℕ) :=
  ((pref a x 0:ℚ) + fractional a x (i n)) * steps a j n

variable [Sampling] {T : Type} [Fintype T] {B M p : ℕ} [Fact p.Prime] {x : ℝ}
  {z : T → ℕ → ℚ} {P : ℕ → ℕ → Prop} {j : ℕ → ℕ}

private theorem finish (h : Reading a x B z P) (hj : ∀ᶠ n in along, j n ≤ M*n)
    (hj' : ∀ᶠ n in along, P n (j n)) (i : ℕ → ℕ)
    (hi : ∀ᶠ n in along, P n (i n) ∧ i n ≤ j n ∧ j n < i n+n)
    (hr : Read (primePlace p) (direction p a) z (scaled a x i j)) :
    Read (primePlace p) (direction p a) z (scaled a x j j) := by
  have hex := ((h.plan.and hj').and hi).mono fun n hn =>
    hn.1.1.2.finish _ _ hn.2.1 hn.1.2 hn.2.2.1 hn.2.2.2
  obtain ⟨c,hc⟩ := Ultrafilter.eventually_exists_iff.mp hex
  obtain ⟨e,he⟩ := Ultrafilter.eventually_exists_iff.mp hc
  have hw (u : ℕ → ℕ) : ∀ᶠ n in along, j n - u n ≤ M*n :=
    hj.mono fun _ h => (Nat.sub_le ..).trans h
  apply ((hr.add (.shifted h.base h.moderate c (hw i))).sub
    (.shifted h.base h.moderate e (hw j))).congr
  filter_upwards [hi,he] with n hn hn'
  change fractional a x (j n) =
    fractional a x (i n) + z c n * (a:ℚ)⁻¹^(i n) - z e n * (a:ℚ)⁻¹^(j n) at hn'
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,scaled,steps,hn',
    ← align h.base hn.2.1, ← align h.base (le_refl (j n))]
  ring

private theorem read_to (h : Reading a x B z P) (hj : ∀ᶠ n in along, j n ≤ M*n)
    (hj' : ∀ᶠ n in along, P n (j n)) (L : ℕ) (i : ℕ → ℕ)
    (hi : ∀ᶠ n in along, P n (i n) ∧ i n ≤ j n ∧ j n ≤ i n + L*n)
    (hr : Read (primePlace p) (direction p a) z (scaled a x i j)) :
    Read (primePlace p) (direction p a) z (scaled a x j j) := by
  induction L generalizing i with
  | zero =>
    apply hr.congr
    filter_upwards [hi] with n hn
    simp [scaled,show i n = j n by simpa using hn.2.1.antisymm (by simpa using hn.2.2)]
  | succ L ih =>
    by_cases hlt : ∀ᶠ n in along, i n+n ≤ j n
    · have hex := (h.plan.and hi).mono fun n hn => hn.1.2.step _ hn.2.1
      obtain ⟨c,hc⟩ := Ultrafilter.eventually_exists_iff.mp hex
      obtain ⟨e,he⟩ := Ultrafilter.eventually_exists_iff.mp hc
      obtain ⟨g,hg⟩ := Ultrafilter.eventually_exists_iff.mp he
      obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp hg
      choose! v u hv _ hu hp hmin heq using hs'
      have hvj : ∀ᶠ n in along, v n ≤ j n := by
        filter_upwards [hs,hj',hlt] with n hn hn' hle
        exact hmin n hn _ hn' hle
      refine ih v ?_ ?_
      · filter_upwards [hs,hvj,hi] with n hn hle hi'
        refine ⟨hp n hn,hle,?_⟩
        have := hv n hn
        rw [Nat.succ_mul] at hi'
        omega
      have hw (u : ℕ → ℕ) : ∀ᶠ n in along, j n - u n ≤ M*n :=
        hj.mono fun _ h => (Nat.sub_le ..).trans h
      apply (((hr.add (.shifted h.base h.moderate c (hw i))).sub
        (.shifted h.base h.moderate e (hw u))).add (.shifted h.base h.moderate g (hw u))).congr
      filter_upwards [hs,hvj,hi] with n hn hle hi'
      have he' : fractional a x (v n) =
          fractional a x (i n) + z c n * (a:ℚ)⁻¹^(i n) - z e n * (a:ℚ)⁻¹^(u n) +
            z g n * (a:ℚ)⁻¹^(u n) := heq n hn
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,scaled,steps,he',
        ← align h.base hi'.2.1,← align h.base ((hu n hn).trans hle)]
      ring
    · refine finish h hj hj' i ?_ hr
      filter_upwards [hi,Ultrafilter.eventually_not.mpr hlt] with n hn hlt'
      exact ⟨hn.1,hn.2.1,lt_of_not_ge hlt'⟩

theorem Reading.read (h : Reading a x B z P) (hj : ∀ᶠ n in along, j n ≤ M*n)
    (hj' : ∀ᶠ n in along, P n (j n)) :
    Read (primePlace p) (direction p a) z (scaled a x j j) := by
  refine read_to h hj hj' M (fun _ => 0) ?_ ?_
  · filter_upwards [h.plan,hj] with n hn hn'
    exact ⟨hn.1,Nat.zero_le _,by simpa⟩
  apply (Read.constant h.base (pref a x 0:ℚ) hj).congr
  exact .of_forall fun n => by simp [scaled,fractional]

end TruthMines.DigitIndependence
