import TruthMines.SquarefulTriples.DyadicFactor

/-!
# The predicted leading constant for squareful triples

We use the Legendre-symbol expression (13) on p. 5 of T. D. Browning and
K. Van Valckenborgh, *Sums of three squareful numbers*, arXiv:1106.4472.
The factor at two is their Lemma 2. Our count is ordered, positive and
primitive, with the largest of the three integers bounded by B.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

namespace Form

def oddFactors (m : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ m.primeFactors.erase 2, (1+(legendre p n : ℝ)) / (1+1/(p:ℝ))

/-- The summand of equation (13), including the factor 1/π. -/
def predicted (f : Form) : ℝ := by
  classical
  exact if Squarefree f.weight then
    1 / (π * √((f.weight : ℝ)^3)) * f.sigmaTwo *
      oddFactors f.a ((f.b:ℤ)*f.c) * oddFactors f.b ((f.a:ℤ)*f.c) *
      oddFactors f.c (-(f.a:ℤ)*f.b) else 0

def gamma (m : ℕ) := ∏ p ∈ m.primeFactors.erase 2, ((p : ℝ)/(p+1))

lemma gamma_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    gamma (a*b) = gamma a * gamma b := by
  have he : (a*b).primeFactors.erase 2 =
      a.primeFactors.erase 2 ∪ b.primeFactors.erase 2 := by
    ext p
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    simp only [mem_erase,mem_union,and_or_left]
  have hd : Disjoint (a.primeFactors.erase 2) (b.primeFactors.erase 2) :=
    h.disjoint_primeFactors.mono (erase_subset _ _) (erase_subset _ _)
  rw [gamma,he,prod_union hd]
  rfl

lemma oddFactors_eq (m : ℕ) (n : ℤ) :
    oddFactors m n = oddCount m n * gamma m := by
  rw [oddFactors,oddCount,gamma,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).1.pos
  field_simp

lemma squarefree_weight (f : Form) : Squarefree f.weight ↔ f.Reduced ∧ f.Coprime := by
  rw [TruthMines.Core.NumberTheory.Campana.Form.weight,Nat.squarefree_mul_iff,
    Nat.squarefree_mul_iff,Nat.coprime_mul_iff_left]
  exact ⟨fun ⟨⟨hac,hbc⟩,⟨hab,ha,hb⟩,hc⟩ => ⟨⟨ha,hb,hc⟩,⟨hab,hac,hbc⟩⟩,
    fun ⟨⟨ha,hb,hc⟩,h⟩ => ⟨⟨h.ac,h.bc⟩,⟨h.ab,ha,hb⟩,hc⟩⟩

theorem coefficient_predicted (f : Form) : f.coefficient = f.predicted := by
  unfold predicted
  split
  next hf =>
    obtain ⟨hr,h⟩ := f.squarefree_weight.mp hf
    have hg : f.localProduct = gamma f.a * gamma f.b * gamma f.c := by
      change gamma (f.a*f.b*f.c) = _
      rw [gamma_mul (Nat.mul_pos f.ha f.hb) f.hc (Nat.coprime_mul_iff_left.mpr ⟨h.ac,h.bc⟩),
        gamma_mul f.ha f.hb h.ab]
    rw [coefficient_eq hr h,dyadic hr h,hg,oddCounts,oddFactors_eq,oddFactors_eq,oddFactors_eq]
    ring
  next hf => exact coefficient_zero (mt f.squarefree_weight.mpr hf)

end Form

/-- An absolutely convergent sum of the predicted factors. -/
theorem sum_predicted : HasSum Form.predicted constant := by
  rw [← funext Form.coefficient_predicted]
  exact summable_coefficient.hasSum

theorem browning_van_valckenborgh :
    0 < (∑' f : Form, f.predicted) ∧
    Tendsto (fun B : ℝ => (#(triples B) : ℝ) / √B) atTop (𝓝 (∑' f : Form, f.predicted)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1/288 → ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples B) : ℝ) - (∑' f : Form, f.predicted) * √B| ≤ K * B^(1/2-δ) := by
  rw [sum_predicted.tsum_eq]
  exact ⟨constant_pos,asymptotic,fun _ => power_saving⟩

end SquarefulTriples
