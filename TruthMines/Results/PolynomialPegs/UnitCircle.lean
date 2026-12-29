module

public import TruthMines.Results.PolynomialPegs.Matching
public import TruthMines.Results.PolynomialPegs.Readout

@[expose] public noncomputable section
namespace TruthMines.PolynomialPegs
open Set Polynomial Filter Topology
variable {d : ℕ} {ι : Type} [Fintype ι]

theorem Nodes.on_tail (s : Nodes d ι) (hd : 0 < d) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ {r θ f : ℝ → ℝ} {M T : ℝ},
    Winding r θ f M μ → 0 ≤ T →
    ∃ (Q : ℂ[X]) (u : ι → ℝ), Q.natDegree = d ∧ Function.Injective u ∧
      ∀ i, T ≤ u i ∧ Q.eval (s.z i) = trace r θ (u i) := by
  classical
  have hn : 3 ≤ Fintype.card ι := by rw [s.size]; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨B,hB⟩ := Weights.choose hn (s.weight a) (s.full_support a) (s.weight_sum a)
  obtain ⟨H⟩ := s.existsChart a
  obtain ⟨τ⟩ := B.tolerance (lt_min H.pos (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨μ,⟨hμ,hμ'⟩,hp⟩ := (below_one.and
    (findPattern B.p_pos B.q_pos B.pq τ.low τ.high)).exists
  refine ⟨μ,hμ,hμ',?_⟩
  intro r θ f M T h hT
  have hm := margin_pos ι h.width
  obtain ⟨P⟩ := hp T h.slow hm
  obtain ⟨c,hc,hh,hj⟩ := slots h.width (B.offset τ P) (fun i => (s.z i)^d)
    (fun i => by rw [norm_pow,s.unit i,one_pow])
  let D : Times P := ⟨c,hh,hj⟩
  obtain ⟨x,hx,hz,hangle⟩ := D.simultaneous h hT H.phase_cont H.phase_bd
  let t := clock P (x none)
  let y := D.relative r x
  have hs : ∀ i, |y i - 1| ≤ min H.δ (1/2) :=
    B.balanced_close τ P h.slow hμ hμ' hm (clock_mem (hx none)) _ (D.bands h hT hx) hz
  have hy (i : ι) := (le_min_iff.mp (hs i)).1
  have ha := D.adjusted_eq h hT hx (fun i => (le_min_iff.mp (hs i)).2)
  have hv : B.value y = 0 := by
    change ∑ i, B.w i * (D.measure r x i / f t) = 0
    unfold Weights.value at hz
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
  have he : s.defect a y = 0 := by
    rw [s.decompose]
    unfold Weights.value at hv
    rcases hB with he|he
    · rwa [he] at hv
    · simpa [he,neg_mul] using hv
  let v := D.anchor θ x + t
  refine ⟨H.out y v (f t), D.run x, H.exact_degree y v (h.slow.pos _), D.distinct h.width hx, ?_⟩
  intro i
  have ht := D.after h.width hx i
  refine ⟨ht,?_⟩
  unfold trace
  rw [ha i,hangle i,← add_assoc,← add_assoc,← add_assoc, add_assoc (D.anchor θ x + clock P (x none))]
  exact H.read y hy he i v (B.offset τ P i + c i) (hc i)
    (h.positive _ (hT.trans ht)) (h.slow.pos _) rfl

end TruthMines.PolynomialPegs
