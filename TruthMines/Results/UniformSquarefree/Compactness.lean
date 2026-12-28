module

public import TruthMines.Results.UniformSquarefree.Bounds
public import TruthMines.Results.SquarefreeBoxes.Preparation

/-! # One exceptional divisor for all polynomials of bounded degree -/

@[expose] public section

open Filter Real Polynomial SquarefreeBoxes
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {d r : ℕ} {ε : ℝ}

theorem sequence_bound (u : Ultrafilter ℕ) {f : ℕ → ℤ[X]} {H : ℕ → ℝ} {N : ℕ → ℕ}
    (hi : ∀ i, Input (f i) d (N i) (H i)) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (L : ℕ) (C : ℝ), 0 < C ∧
      ∀ᶠ i in u, Witness (f i) (r+1) (N i) (H i) ε L C := by
  obtain ⟨τ,ft,j,p,ha,hc,hq⟩ := dominate u d f (fun i => (hi i).degree) (fun i => (hi i).simple)
  let t (i : ℕ) := data (f i) ∘ j
  have ht (i a) : (t i a : ℝ) ≤ H i := data_le (hi i).bounded _
  obtain ⟨G,hG,hg⟩ := certificate_resultant hc
  obtain ⟨A,L,hA,ho⟩ := output_size G
  obtain ⟨P,K,H₀,hP,hK,h⟩ := short_class_bound p hε
  let B := max 1 H₀
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨L+1,max A ((2*K + (p.natDegree + 1)) * B^ε),hA.trans_le (le_max_left ..),?_⟩
  filter_upwards [hq,eventually_output ha hG,eventually_inside ha ht,
    eventually_nonzero ha hP] with i hd hn hi' hp
  have hH := (hi i).one
  have hH' : H i ≤ B * H i := le_mul_of_one_le_left (zero_le_one.trans hH) hB
  have h₀ : H₀ ≤ B * H i :=
    (le_max_right ..).trans (le_mul_of_one_le_right (zero_le_one.trans hB) hH)
  have ht' : Inside (B * H i) (t i) := fun j => ⟨(hi' j).1,(ht i j).trans hH'⟩
  exact make_witness (hi i) hr hε hB (h _ (hH.trans hH') h₀ _ ht' hp)
    (hg (t i)) hn (ho _ hH (t i) (ht i)) hd

theorem uniform_witness (d : ℕ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (L : ℕ) (C : ℝ), 0 < C ∧ ∀ {f N H}, Input f d N H →
      Witness f (r+1) N H ε L C := by
  by_contra hn
  push Not at hn
  choose f N H hi hbad using fun i : ℕ => hn i (i+1) (by positivity)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨L,C,hC,h⟩ := sequence_bound u hi hr hε
  obtain ⟨b,hb⟩ := exists_nat_ge C
  have he (a : ℕ) : ∀ᶠ i in u, a ≤ i := (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,hw,hL,hb'⟩ := (h.and ((he L).and (he b))).exists
  exact hbad i (hw.mono (hi i).pos (hi i).one hC hL
    ((hb.trans (Nat.cast_le.mpr hb')).trans (le_add_of_nonneg_right zero_le_one)))

end UniformSquarefree
