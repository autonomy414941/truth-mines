module

public import TruthMines.MahlerPeriods.RecurrentColumns

/-!
# Exact criterion for arbitrary finite alphabets of periods

Encode a number by a finite-valued sequence on the places q^n. The
differential of the encoding is a linear combination of differentials
of sparse sums for the recurrent columns. Its kernel is precisely the
space of relations among the input sequences modulo finite support.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Finset KaehlerDifferential

local notation "P" => Curves.periodField
local notation "δ" => D Curves.periodField ℂ

/-- A series on the places q^n with digits drawn from the period field. -/
def digitSum (q b : ℕ) (u : ℕ → P) : ℂ :=
  ∑' n, (u n : ℂ) * (b : ℂ)⁻¹ ^ (q ^ n)

variable {I V : Type} {q b : ℕ}

theorem digitSum_decode [Fintype V] (hq : 1 < q) (hb : 1 < b)
    (w : ℕ → V) (c : V → P) :
    digitSum q b (c ∘ w) =
      ∑ v, (c v : ℂ) * sparseValue q b {n | w n = v} := by
  let f (n : ℕ) := (b : ℂ)⁻¹ ^ (q ^ n)
  let A (v : V) := {n | w n = v}
  have hf (v : V) : Summable ((A v).indicator f) :=
    (Gaps.summable_powers hq (Gaps.norm_inv_lt_one hb)).indicator _
  calc
    _ = ∑' n, ∑ v, (c v : ℂ) * (A v).indicator f n := by
      apply tsum_congr
      intro n
      rw [sum_eq_single_of_mem (w n) (mem_univ _)]
      · rw [Set.indicator_of_mem (show n ∈ A (w n) from rfl)]
        rfl
      · intro v _ hv
        rw [Set.indicator_of_notMem (show n ∉ A v from Ne.symm hv), mul_zero]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun v _ => (hf v).mul_left (c v : ℂ))]
      exact sum_congr rfl fun v _ => (hf v).tsum_mul_left (c v : ℂ)

private theorem differential [Fintype V] (hq : 1 < q) (hb : 1 < b)
    (w : ℕ → V) (c : V → P) :
    δ (digitSum q b (c ∘ w)) =
      ∑ v, (c v : ℂ) • δ (sparseValue q b {n | w n = v}) := by
  rw [digitSum_decode hq hb w c, map_sum]
  apply sum_congr rfl
  intro v _
  rw [Derivation.leibniz, show δ (c v : ℂ) = 0 from (δ).map_algebraMap (c v), smul_zero, add_zero]

theorem finite_columns [Finite I] (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite) :
    ∃ (V : Type) (_ : Fintype V) (w : ℕ → V) (a : I → V → P), ∀ i, u i = a i ∘ w := by
  let col (n : ℕ) (i : I) := u i n
  have hc : (Set.range col).Finite := by
    refine (Set.Finite.pi' hu).subset ?_
    rintro _ ⟨n, rfl⟩
    exact fun _ => ⟨n, rfl⟩
  let _ := hc.fintype
  let w := Set.rangeFactorization col
  let a (i : I) (v : Set.range col) := v.val i
  exact ⟨_, inferInstance, w, a, fun _ => rfl⟩

private theorem finite_relations [Fintype I] (hq : 1 < q) (hb : 1 < b)
    (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite) (c : I → ℂ) :
    (∑ i, c i • δ (digitSum q b (u i))) = 0 ↔
      ∀ᶠ n in atTop, ∑ i, c i * (u i n : ℂ) = 0 := by
  obtain ⟨V, _, w, a, ha⟩ := finite_columns u hu
  have h (i : I) : δ (digitSum q b (u i)) =
      ∑ v, (a i v : ℂ) • δ (sparseValue q b {n | w n = v}) := by
    rw [ha i]
    exact differential hq hb w (a i)
  simp_rw [h, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul]
  simp_rw [ha]
  exact Gaps.recurrent_kernel hq hb w (fun v => ∑ i, c i * (a i v : ℂ))

theorem digitSum_relations (hq : 1 < q) (hb : 1 < b)
    (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite)
    (s : Finset I) (c : I → ℂ) :
    (∑ i ∈ s, c i • δ (digitSum q b (u i))) = 0 ↔
      ∀ᶠ n in atTop, ∑ i ∈ s, c i * (u i n : ℂ) = 0 := by
  have he := finite_relations hq hb (fun i : s => u i.val)
    (fun i => hu i.val) (fun i => c i.val)
  have h (f : I → ℂ) : ∑ i ∈ s, f i = ∑ i : s, f i.val := (s.sum_attach f).symm
  rw [← s.sum_attach]
  simp_rw [h (fun i => c i * (u i _ : ℂ))]
  exact he

/-- At fixed integer bases, finite-alphabet expansions with period
digits are algebraically independent over the period field exactly
when their sequences are linearly independent modulo finite support. -/
theorem digitSum_algebraicIndependent_iff (hq : 1 < q) (hb : 1 < b)
    (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite) :
    AlgebraicIndependent P (fun i => digitSum q b (u i)) ↔
      ∀ (s : Finset I) (c : I → ℂ), (∀ᶠ n in atTop, ∑ i ∈ s, c i * (u i n : ℂ) = 0) →
        ∀ i ∈ s, c i = 0 := by
  rw [Fields.ai_iff_li_differential, linearIndependent_iff']
  exact forall_congr' fun s => forall_congr' fun c =>
    imp_congr_left (digitSum_relations hq hb u hu s c)

end TruthMines.MahlerPeriods
