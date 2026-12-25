module

public import TruthMines.Results.SevenQuadratics.Domination

/-! Truncate the summable majorant before choosing the discrepancy tolerance. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

lemma truncate {α : Type} {F G : α → ℝ} (hf : Summable F) (hg : ∀ i, 0 ≤ G i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Finset α, ∑ i ∈ T, min (F i) (G i * δ) ≤ ε := by
  obtain ⟨K,hK⟩ := summable_iff_vanishing.mp hf _ (Iio_mem_nhds (half_pos he))
  let D := ∑ i ∈ K, G i
  have hd : 0 ≤ D := sum_nonneg fun i _ ↦ hg i
  let δ := (ε/2)/(D+1)
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,fun T ↦ ?_⟩
  have h1 : (∑ i ∈ T with i ∈ K, G i) ≤ D := by
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (mem_filter.mp hi).2) fun i _ _ ↦ hg i
  have h2 : (∑ i ∈ T with i ∉ K, F i) < ε/2 :=
    hK _ (disjoint_left.mpr fun _ hi ↦ (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not T (· ∈ K)]
  calc
    _ ≤ (∑ i ∈ T with i ∈ K, G i * δ) + ∑ i ∈ T with i ∉ K, F i :=
      add_le_add (sum_le_sum fun _ _ ↦ min_le_right _ _) (sum_le_sum fun _ _ ↦ min_le_left _ _)
    _ ≤ (D+1)*δ + ε/2 := by rw [← sum_mul]; gcongr; linarith
    _ = ε := by rw [show (D+1)*δ = ε/2 from mul_div_cancel₀ _ (by positivity)]; ring

/-- An L¹ estimate on a grid fine enough for exact Fourier inversion. -/
theorem sum_all {Q : Form} (hQ : Q.Generic) {M : ℕ} [NeZero M] (hM : 32 ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : ℕ} [NeZero X] {f : I → ℤ → ℂ} {g h : ℤ → ℂ},
      BoxInputs X f g h → Cancels X f g h δ →
      sampleMass Q X f g h (univ : Finset (Sample M X)) ≤ ε * (X:ℝ)^7 := by
  obtain ⟨F,G,hf,_,hg,hd⟩ := domination hQ hM
  obtain ⟨δ,hδ,ht⟩ := truncate hf hg he
  refine ⟨δ,hδ,?_⟩
  intro X hx f g h hb hc
  choose q J r ha using (dirichlet (M := M) (X := X))
  let π := fun k ↦ (q k,J k)
  let T := univ.image π
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht T) (by positivity : 0 ≤ (X:ℝ)^7))
  rw [sum_mul,sampleMass]
  apply sum_count π (fun k hk ↦ mem_image_of_mem π hk)
  intro p hp S _ hS
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  have : NeZero (q k) := ⟨(ha k).pos.ne'⟩
  have ha' (l) (hl : l ∈ S) : Arc l (q k) (J k) (r l) := by
    have e := Prod.mk.inj (hS l hl)
    rw [← e.1,← e.2]
    exact ha l
  obtain ⟨h1,h2⟩ := hd (ha k).den ha' hb
  rcases le_total (F (π k)) (G (π k) * δ) with hle|hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2 δ hδ.le hc

end TruthMines.Results.SevenQuadratics
