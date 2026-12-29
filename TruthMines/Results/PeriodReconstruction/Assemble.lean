module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Low
public import TruthMines.Results.PeriodReconstruction.Pairs

/-! Count the low terms and combine them with pairs in the middle subspace. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable [Fintype σ]

private theorem count (e : σ → ℕ) (d r : ℕ)
    (hc : Fintype.card σ = r+r)
    (τ : Equiv.Perm σ) (he : ∀ i, d ≤ e (τ i) + e i)
    (L M : Finset σ) (hl : ∀ i, i ∈ L ↔ 2*e i < d)
    (hm : ∀ i, i ∈ M ↔ 2*e i = d) : L.card ≤ r ∧ M.card ≤ (r-L.card)+(r-L.card) := by
  classical
  let H := univ.filter fun i => d < 2*e i
  have hh (i : σ) : i ∈ H ↔ d < 2*e i := by simp [H]
  have hlh : L.card ≤ H.card := by
    apply card_le_card_of_injOn τ _ τ.injective.injOn
    intro i hi
    exact (hh _).mpr (by have := (hl _).mp hi; have := he i; omega)
  have hd : Disjoint L M := disjoint_left.mpr fun i h1 h2 => by
    have ha := (hl i).mp h1
    have hb := (hm i).mp h2
    omega
  have hd' : Disjoint (L ∪ M) H := by
    apply disjoint_left.mpr
    intro i hi hj
    rw [mem_union, hl, hm] at hi
    rw [hh] at hj
    omega
  have hcard := card_le_univ ((L ∪ M) ∪ H)
  rw [card_union_of_disjoint hd', card_union_of_disjoint hd] at hcard
  omega

omit [Fintype σ] in
private theorem mid_mem (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K)) (d : ℕ)
    (M : Finset σ) (hm : ∀ i, i ∈ M ↔ 2*e i = d)
    (hg : ∀ i, (g i).IsHomogeneous (e i)) (hi : I = Ideal.span (Set.range g))
    {a : MvPolynomial σ K} (ha : a ∈ Submodule.span K (Set.range fun i : M => g i)) :
    a ∈ I ∧ a.IsHomogeneous (d/2) ∧ a.IsHomogeneous (d-d/2) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    have hd := (hm _).mp i.property
    rw [show d/2 = e i by omega, show d-e i = e i by omega, hi]
    exact ⟨Ideal.mem_span_range_self, hg i, hg i⟩
  | zero => exact ⟨I.zero_mem, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _⟩
  | add a b _ _ ha hb => exact ⟨I.add_mem ha.1 hb.1, ha.2.1.add hb.2.1, ha.2.2.add hb.2.2⟩
  | smul a p _ hp =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact ⟨I.mul_mem_left _ hp.1, hp.2.1.C_mul a, hp.2.2.C_mul a⟩

/-- A presentation in the parameter ideal. Minimality will be proved
independently by comparing the determinants of the change of generators. -/
theorem assemble [IsAlgClosed K] [CharZero K]
    (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K)) (d r : ℕ)
    (hc : Fintype.card σ = r+r) (hd : 2 ≤ d)
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (hi : I = Ideal.span (Set.range g))
    (τ : Equiv.Perm σ) (ht : ∀ i, d ≤ e (τ i) + e i)
    (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (hs : F ∈ I ^ 2) :
    ∃ (a : Fin r → ℕ) (u v : Fin r → MvPolynomial σ K),
      (∀ i, 0 < a i ∧ a i < d ∧ (u i).IsHomogeneous (a i) ∧
        (v i).IsHomogeneous (d-a i) ∧ u i ∈ I ∧ v i ∈ I) ∧ (∑ i, u i * v i) = F := by
  classical
  let L := univ.filter fun i => 2*e i < d
  let M := univ.filter fun i => 2*e i = d
  have hl (i : σ) : i ∈ L ↔ 2*e i < d := by simp [L]
  have hm (i : σ) : i ∈ M ↔ 2*e i = d := by simp [M]
  let U := Submodule.span K (Set.range fun i : M => g i)
  have hU (i : σ) (h : i ∈ M) : g i ∈ U :=
    Submodule.subset_span ⟨⟨i,h⟩, rfl⟩
  obtain ⟨b,hb,q,hq,hbq⟩ := low_mid g e I d L M hl hm hi hg U hU F hF hs
  have := FiniteDimensional.span_of_finite K (Set.finite_range fun i : M => g i)
  let t := r - L.card
  have hc' := count e d r hc τ ht L M hl hm
  have hM : Module.finrank K U ≤ t+t := by
    apply le_trans _ hc'.2
    simpa only [Fintype.card_coe, Set.finrank, U] using
      (finrank_range_le_card (R := K) (fun i : M => g i))
  obtain ⟨x,y,hx,hy,hxy⟩ := paired_products t U hM q hq
  let T := (↥L ⊕ Fin t)
  let a : T → ℕ := Sum.elim (fun i : L => e i) (fun _ => d/2)
  let u : T → MvPolynomial σ K := Sum.elim (fun i : L => g i) x
  let v : T → MvPolynomial σ K := Sum.elim b y
  have hm' (i : T) : 0 < a i ∧ a i < d ∧ (u i).IsHomogeneous (a i) ∧
      (v i).IsHomogeneous (d-a i) ∧ u i ∈ I ∧ v i ∈ I := by
    cases i with
    | inl i =>
      have hl' := (hl _).mp i.property
      have hgi : g i ∈ I := by rw [hi]; exact Ideal.mem_span_range_self
      exact ⟨he i, show e i < d by omega, hg i, (hb i).2, hgi, (hb i).1⟩
    | inr i =>
      have hx' := mid_mem g e I d M hm hg hi (hx i)
      have hy' := mid_mem g e I d M hm hg hi (hy i)
      exact ⟨show 0 < d/2 by omega, show d/2 < d by omega,
        hx'.2.1, hy'.2.2, hx'.1, hy'.1⟩
  have hT : Fintype.card (Fin r) = Fintype.card T := by
    simp only [T, Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, t]
    omega
  let Z := Fintype.equivOfCardEq hT
  refine ⟨a ∘ Z, u ∘ Z, v ∘ Z, fun i => hm' (Z i), ?_⟩
  rw [show (∑ i, (u ∘ Z) i * (v ∘ Z) i) = ∑ i, u i * v i from
    Equiv.sum_comp Z (fun i => u i * v i)]
  change (∑ i : ↥L ⊕ Fin t, u i * v i) = _
  rw [Fintype.sum_sum_type]
  rw [hxy] at hbq
  exact hbq

end TruthMines.Results.PeriodReconstruction
