module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Jets
public import TruthMines.Results.PeriodReconstruction.Gradient

/-! From lifting all tangent directions to the full ordinary ideal cube. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable {I : Ideal (MvPolynomial σ K)} {φ ψ : MvPolynomial σ K →ₗ[K] K} {N d : ℕ}

private theorem reduce_two {F : MvPolynomial σ K} (ha : Apolar I φ)
    (red : ∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P))
    {g h : MvPolynomial σ K} (hg : g ∈ I) (hh : h ∈ I) (p : MvPolynomial σ K) (k : σ) :
    ψ (g * h * p * pderiv k F) = 0 := by
  rw [mul_comm, red]
  suffices hx : pderiv k (g*h*p) ∈ I by simpa using (ha _).mp hx 1
  rw [pderiv_mul, pderiv_mul]
  exact I.add_mem (I.mul_mem_right _
    (I.add_mem (I.mul_mem_left _ hh) (I.mul_mem_right _ hg)))
    (I.mul_mem_right _ (I.mul_mem_right _ hg))

private theorem of_generators (g : σ → MvPolynomial σ K) (hi : I = Ideal.span (Set.range g))
    (hz : ∀ i j k p, ψ (g i * g j * g k * p) = 0) (P : MvPolynomial σ K) (hp : P ∈ I ^ 3) :
    ψ P = 0 := by
  rw [hi, pow_succ, sq, Ideal.span_mul_span, Ideal.span_mul_span] at hp
  suffices h : ∀ p, ψ (P * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := hx
    exact hz i j k
  | zero => simp
  | add x y _ _ hx hy =>
    intro p
    rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    intro p
    rw [smul_eq_mul, mul_comm a x, mul_assoc, hx]

/-- The possible generators of degree d−1 are handled by gradient
reduction. Only degree d−2 has to fit into the shorter numerator slot. -/
theorem jetCube [Fintype σ] [CharZero K]
    (F : MvPolynomial σ K) (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (hd : 2 ≤ d) (hb : 2*d ≤ N+2) (hF : F.IsHomogeneous d)
    (hs : AtDegree ψ (N+d)) (ha : Apolar I φ)
    (hi : I = Ideal.span (Set.range g))
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (hgrad : ∀ k, pderiv k F ∈ I)
    (red : ∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P))
    (hp : ∃ L : ℕ, ∀ i, X i ^ (L+1) ∈ Ideal.span (Set.range fun k => pderiv k F))
    (hj : ∀ P ∈ I, P.IsHomogeneous d →
      ∃ Q : MvPolynomial σ K, Q.IsHomogeneous d ∧
        ∀ R : MvPolynomial σ K, R.IsHomogeneous (N-d) → ψ (P^2 * R) = 2 * φ (Q * R)) :
    ∀ P ∈ I ^ 3, ψ P = 0 := by
  obtain ⟨L, hL⟩ := hp
  have hm (i : σ) : g i ∈ I := by rw [hi]; exact Ideal.mem_span_range_self
  obtain ⟨hle, hspan⟩ := gradient_span g e he hg (fun k => pderiv k F)
    (d-1) L (fun _ => hF.pderiv) (by rw [← hi]; exact hgrad) hL
  apply of_generators g hi
  intro i j k p
  let f := ψ.comp (LinearMap.mul K (MvPolynomial σ K) (g j * g k * p))
  have hz (s : σ) : f (pderiv s F) = 0 := reduce_two ha red (hm j) (hm k) p s
  have hlow (r : σ) (hr : e r < d-1) (q : MvPolynomial σ K) : f (q * g r) = 0 := by
    change ψ (g j * g k * p * (q * g r)) = 0
    rw [show g j * g k * p * (q * g r) = g r * g j * g k * (p*q) by ac_rfl]
    apply jet_product ha hs hj (by omega) (hm r) (hm j) (hm k) (hg r) (hg j) (hg k)
    · omega
    · exact (hle j).trans (Nat.sub_le _ _)
    · exact (hle k).trans (Nat.sub_le _ _)
  rw [show g i * g j * g k * p = g j * g k * p * g i by ac_rfl]
  exact hspan f hz hlow i

end TruthMines.Results.PeriodReconstruction
