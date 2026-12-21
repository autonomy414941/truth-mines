module

public import TruthMines.MahlerCount.Window
public import Mathlib.Data.Set.Card

/-!
# Uniform counting bound with a finite choice of scales
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


/-- All integer polynomials of exact degree `d` and Mahler measure at most `T`. -/
def family (d : ℕ) (T : ℝ) : Set (Polynomial ℤ) :=
  {p | p.natDegree = d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ T}

variable {d N J : ℕ} {T : ℝ}

private theorem indices_cost (h : Window d N J T) :
    (((range (d+1)) ×ˢ (range (d+1))).card:ℝ) ≤
      Real.exp (4*overhead d N) := by
  obtain ⟨_,_,hh,_⟩ := h.overhead_bounds
  have hd := h.ten
  have hp : (0:ℝ) < d := by exact_mod_cast h.pos.trans_le h.le
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)))
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hp,
    card_product, card_range]
  have h2 : d+1 ≤ d^2 := by nlinarith
  exact_mod_cast (Nat.mul_le_mul h2 h2).trans (le_of_eq (by ring) : d^2*d^2 ≤ d^4)

theorem finite_estimate (h : Window d N J T) (s : Finset (Polynomial ℤ))
    (hs : (s:Set (Polynomial ℤ)) ⊆ family d T) :
    (s.card:ℝ) ≤ Real.exp (mainCost d J T + 2204*overhead d N) := by
  let I := range (d+1) ×ˢ range (d+1)
  let A (i : ℕ × ℕ) := s.filter (fun p =>
    Cheap d N J i.1 i.2 T ∧ classAt d i.1 i.2 T p)
  have hc : s ⊆ I.biUnion A := by
    intro p hp
    obtain ⟨hd,hT⟩ := hs hp
    obtain ⟨S, hS, t, ht, h1, h2⟩ := exists_class h hd hT
    exact mem_biUnion.mpr ⟨(S,t), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hS),
      mem_range.mpr (Nat.lt_succ_of_le ht)⟩, mem_filter.mpr ⟨hp, h1, h2⟩⟩
  let E := mainCost d J T + 2200*overhead d N
  have ha (i : ℕ × ℕ) : ((A i).card:ℝ) ≤ Real.exp E := by
    by_cases h0 : (A i).Nonempty
    · obtain ⟨p,hp⟩ := h0
      have hh := (mem_filter.mp hp).2.1
      refine le_trans ?_ (class_cost h hh)
      exact_mod_cast class_card hh.2.1 (A i) (t := i.2) (fun q hq => (mem_filter.mp hq).2.2)
    rw [not_nonempty_iff_eq_empty.mp h0, card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  calc
    _ ≤ ((∑ i ∈ I, (A i).card : ℕ):ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ (I.card:ℝ) * Real.exp E := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul I _ _ (fun i _ => ha i)
    _ ≤ Real.exp (4*overhead d N) * Real.exp E :=
      mul_le_mul_of_nonneg_right (indices_cost h) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; unfold E; congr 1; ring

/-- Two free positive integers control the tradeoff. The main term comes from
the signatures of the exceptional roots. The second term pays for the sample,
the leading coefficient, the patches, and the union over descriptions. -/
theorem quantitative (h : Window d N J T) :
    (family d T).Finite ∧
    ((family d T).ncard:ℝ) ≤ Real.exp (176*d*Real.log T/J + 2204*(d/N)*(1+Real.log d)) := by
  have hf : (family d T).Finite := by
    by_contra hinf
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (mainCost d J T + 2204*overhead d N))
    obtain ⟨s,hs,hh⟩ := Set.Infinite.exists_subset_card_eq hinf n
    exact hn.not_ge (hh ▸ finite_estimate h s hs)
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  have hh := finite_estimate h hf.toFinset hf.coe_toFinset.subset
  unfold mainCost overhead at hh
  rwa [mul_assoc (2204:ℝ)]

end TruthMines.MahlerCount
