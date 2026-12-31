module

public import TruthMines.Results.PowerTwists.BoxCount
public import TruthMines.Results.RationalTwists.Blocks

/-!
# The upper bound for absolute twist labels

Choose just one primitive representative of each absolute label.
All regular representatives are covered by the scale sum. The finite
exceptional set of the cover is paid for just once.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {m : ℕ}

theorem upper (hm : 2 ≤ m) (hr : 0 < F.natDegree) (hf : Simple F) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ B Z : ℝ, 0 < B ∧ ∀ T : ℕ, (#(labels F m (2^T)):ℝ) ≤
      B * ((2:ℝ)^T)^exponent m F.natDegree * ((T:ℝ)+1)^logarithms m F.natDegree + Z := by
  obtain ⟨f⟩ := Simple.cover hf
  obtain ⟨B,hB,h⟩ := all_boxes f hf hr hF hm hg
  obtain ⟨Z,_,hz⟩ := exceptions f
  refine ⟨B,Z,hB,?_⟩
  intro T
  let S := labels F m (2^T)
  have he (d : ℕ) (hd : d ∈ S) : ∃ p, represents F m d p := (mem_labels.mp hd).2.2
  choose! g hg using he
  have hi : Set.InjOn g ↑S := by
    intro d hd e he hx
    have hu := (hg d hd).2
    rw [hx] at hu
    exact unique_label (mem_labels.mp hd).2.1 (mem_labels.mp he).2.1
      (hu.symm.trans (hg e he).2)
  rw [← card_image_of_injOn hi,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (T:ℝ)]
  apply (h T).or hz
  intro p hp
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have hu := hg d hd
  by_cases hv : marked f (g d) = 0
  · exact Or.inr ⟨hu.1,hv⟩
  obtain ⟨hle,hd',_⟩ := mem_labels.mp hd
  obtain ⟨s,y,l,u⟩ := choose_split (by omega : 0 < m) hF hd' hu
  obtain ⟨t,ht,ht'⟩ := u.locate hle
  exact Or.inl ⟨t,⟨hu.1,hv⟩,s,ht,y,l,d,u,ht'⟩

end PowerTwists
