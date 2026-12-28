module

public import TruthMines.Results.PolynomialPegs.UnitCircle
public import TruthMines.Results.PolynomialPegs.Envelope

@[expose] public noncomputable section
namespace TruthMines.PolynomialPegs
open Set Filter Topology Polynomial
variable {d : ℕ} {ι : Type} [Fintype ι]

/-- In every tail of a winding arc with no exponential upper bound
on its radius, inscribe any 2d+2 distinct concyclic points by a complex
polynomial of degree exactly d, injectively on those points.

The parameter μ depends only on the nodes. Between points of comparable
radii the change in angle may differ from elapsed time by any fixed bound.
After a fixed delay the squared radius can never exceed its earlier value
by a factor greater than 1/μ. Both coordinates may reverse repeatedly. -/
theorem polynomial_inscriptions (hd : 0 < d) (hn : Fintype.card ι = 2*d+2)
    (z : ι → ℂ) (hin : Function.Injective z)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hc : ∀ i, ‖z i - c‖ = R) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ (r θ : ℝ → ℝ) (M T : ℝ),
      Continuous r → Continuous θ →
      (∀ t ≥ 0, 0 < r t) → Tendsto r atTop (𝓝 0) →
      (¬∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ t in atTop, r t ≤ C * Real.exp (-a*t)) →
      (∀ s ≥ 0, ∀ t ≥ 0, r t ≤ 2*r s → r s ≤ 2*r t →
        |(θ t-t) - (θ s-s)| ≤ M) →
      (∀ s ≥ 0, ∀ t ≥ s+M, μ * r t ^ 2 ≤ r s ^ 2) →
      0 ≤ T → InjOn (trace r θ) (Ici T) →
      ∃ P : ℂ[X], P.natDegree = d ∧ Function.Injective (fun i => P.eval (z i)) ∧
        ∀ i, ∃ t ≥ T, P.eval (z i) = (r t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  have hu : (R : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  let s : Nodes d ι := {
    z := fun i => (R : ℂ)⁻¹ * (z i - c)
    unit := fun i => by
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hc i,
        inv_mul_cancel₀ hR.ne']
    inj := fun _ _ he => hin (sub_left_inj.mp (mul_left_cancel₀ hu he))
    size := hn }
  obtain ⟨μ,hμ,hμ',hgo⟩ := s.on_tail hd
  refine ⟨μ,hμ,hμ',?_⟩
  intro r θ M T hr ht hp hz hne hθ hdrop hT hs
  obtain ⟨f,h⟩ := envelope hμ hμ' hr ht hp hz hne hθ hdrop
  obtain ⟨Q,u,hq,hi,hval⟩ := hgo h hT
  let P := Q.comp (C (R : ℂ)⁻¹ * (X-C c))
  have he (i : ι) : P.eval (z i) = trace r θ (u i) := by
    unfold P
    rw [eval_comp,eval_mul,eval_C,eval_sub,eval_X,eval_C]
    exact (hval i).2
  refine ⟨P,?_,?_,fun i => ⟨u i,(hval i).1,he i⟩⟩
  · unfold P
    rw [natDegree_comp,natDegree_C_mul_of_isUnit hu.isUnit,
      natDegree_X_sub_C,mul_one,hq]
  · intro i j hij
    exact hi (hs (hval i).1 (hval j).1 ((he i).symm.trans (hij.trans (he j))))

end TruthMines.PolynomialPegs
