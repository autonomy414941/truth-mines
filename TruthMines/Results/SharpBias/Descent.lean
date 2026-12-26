module

public import TruthMines.Results.SharpBias.Complex
public import TruthMines.Results.SharpBias.Weights

/-! If a coordinate times a cycle is a boundary, a smaller problem
on the coordinate hyperplane controls the original cycle. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open MvPolynomial Finset Matrix
noncomputable section

variable {K σ : Type*} [Field K] [DecidableEq σ] {ι : Type} [Fintype ι] [DecidableEq ι]

def wt (s t : Finset σ) (i : σ) : Deg :=
  (if i ∈ s then 1 else 0, if i ∈ t then 1 else 0)

structure ComplexOn (s t : Finset σ) (D : Matrix ι ι (Poly σ K)) : Prop where
  sq : D * D = 0
  deg : ∀ i j, IsWeightedHomogeneous (wt s t) (D i j) xy
  null : ∀ i ∈ s, ∀ j ∈ t, ∃ n : ℕ, Contracts D ((X i * X j) ^ n)

def Boundary (D : Matrix ι ι (Poly σ K)) (v : ι → Poly σ K) : Prop :=
  ∃ z, D *ᵥ z = v

variable {s t : Finset σ} {D : Matrix ι ι (Poly σ K)} {v : ι → Poly σ K}

theorem ComplexOn.restrict (hd : ComplexOn s t D) {j : σ} {s' t' : Finset σ}
    (hs : s' ⊆ s) (ht : t' ⊆ t) (hjs : j ∉ s') (hjt : j ∉ t')
    (hw : ∀ l, l ≠ j → wt s' t' l = wt s t l) :
    ComplexOn s' t' (D.map (kill j)) := by
  refine ⟨?_, fun i l => kill_hom hw (hd.deg i l), ?_⟩
  · rw [← Matrix.map_mul, hd.sq]
    ext
    simp
  intro i hi l hl
  obtain ⟨n, E, hE⟩ := hd.null i (hs hi) l (ht hl)
  have he := congrArg (RingHom.mapMatrix (m := ι) (kill j)) hE
  rw [map_add, map_mul, map_mul] at he
  refine ⟨n, E.map (kill j), he.trans ?_⟩
  have hi' : i ≠ j := by rintro rfl; contradiction
  have hl' : l ≠ j := by rintro rfl; contradiction
  ext a b
  by_cases hab : a = b <;>
    simp [RingHom.mapMatrix_apply, hi', hl', hab]

omit [DecidableEq ι] in
private theorem lift_boundary {j : σ} (hD : D * D = 0) {z : ι → Poly σ K}
    (hz : D *ᵥ z = (X j : Poly σ K) • v) {p : Poly σ K}
    (hb : Boundary (D.map (kill j)) (kill j p • (kill j ∘ z))) :
    Boundary D (p • v) := by
  obtain ⟨y, hy⟩ := hb
  have hdvd : ∀ i, ∃ a : Poly σ K,
      (p • z - D *ᵥ y) i = X j * a := by
    intro i
    let u := p • z - D *ᵥ y
    have hfix : ∀ a : Poly σ K, kill j (kill j a) = kill j a := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha => by_cases h : i = j <;> simp [ha, h]
    have hh := congrArg (kill j) (congrFun hy i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, map_sum, map_mul, hfix] at hh
    have hv : kill j (u i) = 0 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        dotProduct, map_sub, map_sum, map_mul, hh, sub_self]
    have hd := kill_dvd j (u i)
    rw [hv, sub_zero] at hd
    exact hd
  choose u hu using hdvd
  have he : p • z - D *ᵥ y = (X j : Poly σ K) • u := funext hu
  have hw := congrArg (D *ᵥ ·) he
  rw [mulVec_sub, mulVec_smul, hz, mulVec_mulVec, hD, zero_mulVec, sub_zero,
    smul_comm p, mulVec_smul] at hw
  refine ⟨u, ?_⟩
  funext i
  exact mul_left_cancel₀ (X_ne_zero j) (congrFun hw.symm i)

theorem descend (hD : ComplexOn s t D) {s' t' : Finset σ} {j : σ}
    (hw : ∀ i, i ≠ j → wt s' t' i = wt s t i)
    {m n : Deg} (he : wt s t j + m = xy + n) (hv : Pure (wt s t) m v)
    (hb : Boundary D ((X j : Poly σ K) • v)) :
    ∃ z, Pure (wt s' t') n z ∧ D.map (kill j) *ᵥ z = 0 ∧
      ∀ p : Poly σ K, Boundary (D.map (kill j)) (kill j p • z) → Boundary D (p • v) := by
  have ht := hv.times (isWeightedHomogeneous_X K (wt s t) j)
  rw [he] at ht
  obtain ⟨u, hu, huz⟩ := pure_preimage hD.deg ht hb
  refine ⟨kill j ∘ u, fun i => kill_hom hw (hu i), ?_,
    fun _ => lift_boundary hD.sq huz⟩
  funext i
  rw [← RingHom.map_mulVec, huz]
  simp

end
end TruthMines.Results.SharpBias
