module

public import TruthMines.Results.JacobianDegreeSparsity.Terminal
public import TruthMines.Results.JacobianDegreeSparsity.Gap
public import TruthMines.Results.JacobianDegreeSparsity.Count
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


/-!
# Total degrees of plane Keller pairs

The same terminal divisibility gives a local restriction near the diagonal
and a global upper bound for each fixed maximum degree.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDegreeSparsity

open MvPolynomial JacobianConjecture JacobianDegreeColumn

universe u

variable {K : Type u} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

/-- A terminal edge provides a divisor with numerator bounded by the input gcd. -/
theorem terminal_divisor {g m n : ℕ} (hg : 0 < g) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : m.Coprime n) (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*n)
    (h : IsPlanarKellerPair P Q) :
    ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
      (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) := by
  let f := algebraMap K (AlgebraicClosure K)
  have deg (U : MvPolynomial (Fin 2) K) : (map f U).totalDegree = U.totalDegree := by
    rw [totalDegree,totalDegree,support_map_of_injective U f.injective]
  have hi : Reduced m n := ⟨hm,hn,hc⟩
  apply terminal_of_start hi (K := AlgebraicClosure K)
  apply input_start hg hi ((deg P).trans hp) ((deg Q).trans hq)
  obtain ⟨c,hj⟩ := h
  refine ⟨Units.mk0 (f c) ((map_ne_zero_iff f f.injective).mpr c.ne_zero),?_⟩
  change jacobianBracket _ _ = C (f c)
  have ht := congrArg (map f) hj
  simpa only [jacobianBracket,pderiv_map,map_sub,map_mul,map_C] using ht

/-- In the indicated interval the degree difference must divide both degrees. -/
theorem small_gap_dvd {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (hp : P.totalDegree = a) (hq : Q.totalDegree = a+t)
    (h : IsPlanarKellerPair P Q) (hgap : t^2 < a+(a+t)) :
    t ∣ a := by
  refine divides_of_gap ha ht ?_ hgap
  intro g m n hg hm hn hc h₁ h₂
  exact terminal_divisor hg hm hn hc (hp.trans h₁) (hq.trans h₂) h

/-- For every maximum degree N a single set of size O_ε(N^(1/2+ε))
covers the possible smaller degrees in every characteristic-zero field. -/
theorem keller_degree_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ)/2 + ε) ∧
      ∀ {L : Type u} [Field L] [CharZero L] {F G : MvPolynomial (Fin 2) L},
        IsPlanarKellerPair F G → F.totalDegree ≤ N → G.totalDegree = N →
          F.totalDegree ∈ S := by
  obtain ⟨C,hC,hS⟩ := count_bound hε
  refine ⟨C,hC,fun N hN => ⟨cover N,hS N hN,?_⟩⟩
  intro L _ _ F G h ha hG
  apply mem_cover hN ha
  intro g m n hg hm hn hc h₁ h₂
  exact terminal_divisor hg hm hn hc h₁ (hG.trans h₂) h

end TruthMines.JacobianDegreeSparsity
