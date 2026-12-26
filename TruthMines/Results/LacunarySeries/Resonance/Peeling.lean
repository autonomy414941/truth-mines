module

public import TruthMines.Results.LacunarySeries.Resonance.Block

/-!
# Removing a leading block

In all the tied terms use a common coordinate, translated by the
fixed offset of that term. The removed part is a common polynomial
times the leading relation. It vanishes identically, even after
extracting a Taylor coefficient and multiplying by a stable cutoff.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {e : ι → ℕ → ℕ} {a : ι → ℂ}
  {q : ι → Weight} {I : Finset ι}

def shifted (q : Weight) (m h : ℕ) : PeriodComplex :=
  (taylor (m : PeriodComplex) q).coeff h

def testSum (z : ℂ) (e : ι → ℕ → ℕ) (q : ι → Weight) (a : ι → ℂ)
    (I : Finset ι) (h : ℕ) (M : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ I, z ^ e j n * (shifted (q j) (e j n) h : ℂ) * a j * M n (e j n)

theorem testSum_zero (z : ℂ) (e : ι → ℕ → ℕ) (q : ι → Weight) (a : ι → ℂ)
    (I : Finset ι) : testSum z e q a I 0 (fun _ _ => 1) = exactSum z e q a I := by
  funext n
  simp only [testSum,exactSum,shifted,taylor_coeff_zero,factor,mul_one]
  rfl

namespace Block

variable (B : Block s z e q I)

def restWeight (j : ι) : Weight :=
  if j ∈ B.J then trim (B.d j) (q j) else q j

theorem degree_le (j : ι) : (B.restWeight j).natDegree ≤ (q j).natDegree := by
  unfold restWeight
  split
  · exact trim_degree_le _ _
  · exact le_rfl

theorem smaller : ∑ j ∈ I, length (B.restWeight j) < ∑ j ∈ I, length (q j) := by
  refine Finset.sum_lt_sum ?_ ⟨B.i,B.sub B.mem,?_⟩
  · intro j _
    unfold restWeight
    split
    · rename_i h
      exact (trim_lt _ (B.nz _ h)).le
    · exact le_rfl
  · rw [restWeight,ite_eq_left B.mem]
    exact trim_lt _ (B.nz _ B.mem)

private def common (h : ℕ) (M : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  z ^ e B.i n * algebraMap PeriodComplex ℂ
    (((X + C (e B.i n : PeriodComplex)) ^ (q B.i).natDegree).coeff h) * M n (e B.i n)

private theorem subtract (hzP : z ∈ PeriodComplex) (a : ι → ℂ) (h : ℕ)
    (M : ℕ → ℕ → ℂ) (hM : ∀ k, ∀ᶠ n in s.along, M n (e B.i n + k) = M n (e B.i n))
    (j : ι) :
    ∀ᶠ n in s.along,
      z ^ e j n * (shifted (q j) (e j n) h : ℂ) * a j * M n (e j n) -
      z ^ e j n * (shifted (B.restWeight j) (e j n) h : ℂ) * a j * M n (e j n) =
        B.common h M n * ((B.weight hzP j : ℂ) * a j) := by
  by_cases hj : j ∈ B.J
  · filter_upwards [B.offset j hj,hM (B.d j)] with n he hn
    simp only [common,restWeight,weight,ite_eq_left hj,he,hn,shifted]
    rw [trim_split]
    simp only [B.deg j hj,coeff_add,coeff_C_mul,pow_add]
    change z ^ e B.i n * z ^ B.d j * algebraMap PeriodComplex ℂ (_ + _ * _) * _ * _ -
      _ * algebraMap PeriodComplex ℂ _ * _ * _ =
      _ * (algebraMap PeriodComplex ℂ (_ * _) * _)
    rw [map_add,map_mul,map_mul]
    change _ = _ * (z ^ B.d j * _ * _)
    ring
  · simp [restWeight,weight,hj]

theorem remove (hzP : z ∈ PeriodComplex) (ha : ∑ j ∈ I, (B.weight hzP j : ℂ) * a j = 0)
    (h : ℕ) (M : ℕ → ℕ → ℂ)
    (hM : ∀ k, ∀ᶠ n in s.along, M n (e B.i n + k) = M n (e B.i n)) :
    testSum z e q a I h M =ᶠ[s.along] testSum z e B.restWeight a I h M := by
  filter_upwards [(eventually_all_finset I).mpr (fun j _ => B.subtract hzP a h M hM j)] with n hn
  apply sub_eq_zero.mp
  rw [testSum,testSum,← Finset.sum_sub_distrib, Finset.sum_congr rfl hn, ← Finset.mul_sum,ha,mul_zero]

end Block

/-- Every residual relation lifts to exact identities. One may transfer
the coefficients through any implication on period-linear relations,
select any coefficient of the translated weights and use any multiplier
invariant under fixed shifts. -/
theorem rigidity [Fintype ι] {r : ℝ} {D : ι → ℕ} (hr : 0 < r)
    (hz : z ≠ 0) (h : ‖z‖ < 1) (hzP : z ∈ PeriodComplex) (he : Regular s r e I)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, Separated s (logRate z) (e i) (e j) (D i))
    (hd : ∀ i ∈ I, (q i).natDegree ≤ D i)
    (ha : linear s z r e q a I = 0)
    {c : ι → ℂ}
    (hc : ∀ w : ι → PeriodComplex, ∑ i, (w i : ℂ) * a i = 0 → ∑ i, (w i : ℂ) * c i = 0)
    (l : ℕ) (M : ℕ → ℕ → ℂ)
    (hs : ∀ i ∈ I, ∀ k, ∀ᶠ n in s.along, M n (e i n + k) = M n (e i n)) :
    ∀ᶠ n in s.along, testSum z e q c I l M n = 0 := by
  generalize hm : ∑ j ∈ I, length (q j) = m
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases hn : ∃ i ∈ I, q i ≠ 0
    · obtain ⟨B⟩ := block_exists hz h hd hn hsep
      have hw := B.leading he hr hz hzP ha
      have hsum (b : ι → ℂ) :
          ∑ i ∈ I, (B.weight hzP i : ℂ) * b i = ∑ i, (B.weight hzP i : ℂ) * b i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          by simp [Block.weight,show i ∉ B.J from fun hj => hi (B.sub hj)]
      have hw' := hc _ ((hsum a).symm.trans hw)
      have hr' := B.remove hzP hw 0 (fun _ _ => 1) (fun _ => .of_forall fun _ => rfl)
      rw [testSum_zero,testSum_zero] at hr'
      have hi := ih _ (B.smaller.trans_eq hm) (fun j hj => (B.degree_le j).trans (hd j hj))
        ((he.congr hz hr').symm.trans ha) rfl
      filter_upwards [B.remove hzP ((hsum c).trans hw') l M (hs _ (B.sub B.mem)),hi]
        with n hh hh'
      exact hh.trans hh'
    · push Not at hn
      exact .of_forall fun _ => Finset.sum_eq_zero fun j hj => by simp [hn j hj,shifted]

end TruthMines.LacunarySeries.Resonance
