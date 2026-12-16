import TruthMines.AffinePartitionHardness.PairSums
import TruthMines.AffinePartitionHardness.Optimum

set_option autoImplicit false

namespace AffinePartitionPairGraph
open AffinePartitionPairSums AffinePartitionIncidence AffinePartitionGeometry
  AffinePartitionGraphBridge AffinePartitionMixed AffinePartitionOptimum

theorem common_label_unique {n : Nat} (G : GraphCoordinates n)
    {u v : Nat} (huv : u ≠ v) (a b : PointLabel n)
    (hau : designatedPlane G u a) (hav : designatedPlane G v a)
    (hbu : designatedPlane G u b) (hbv : designatedPlane G v b) : a = b := by
  cases a with
  | vertex a => exact (huv (hau.symm.trans hav)).elim
  | unit i =>
    cases b with
    | vertex b => exact (huv (hbu.symm.trans hbv)).elim
    | unit j =>
      congr
      exact edge_coord_unique G u v i j
        ((private_or_edge_shared u v (G.coord i) huv).mp (by simp [show supports u (G.coord i) = true from hau,show supports v (G.coord i) = true from hav]))
        ((private_or_edge_shared u v (G.coord j) huv).mp (by simp [show supports u (G.coord j) = true from hbu,show supports v (G.coord j) = true from hbv]))

theorem nodup_labels_of_points {n : Nat} (G : GraphCoordinates n) (a b c d : PointLabel n)
    (h : FourDistinct (point G a) (point G b) (point G c) (point G d)) :
    [a,b,c,d].Nodup := by
  simp only [FourDistinct,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or] at *
  grind

theorem graph_unique_plane_completion {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (a b c d e f : Vec n)
    (ha : encodedSupport G V a) (hb : encodedSupport G V b)
    (hc : encodedSupport G V c) (hd : encodedSupport G V d)
    (he : encodedSupport G V e) (hf : encodedSupport G V f)
    (h₁ : FourDistinct a b c d) (h₂ : FourDistinct a b e f)
    (hz₁ : xor4 a b c d = zeroVec) (hz₂ : xor4 a b e f = zeroVec) :
    SamePair c d e f := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨d,hd,rfl⟩ := hd
  obtain ⟨e,he,rfl⟩ := he
  obtain ⟨f,hf,rfl⟩ := hf
  have hv₁ : ∀ p ∈ [a,b,c,d], ValidLabel V p := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have hv₂ : ∀ p ∈ [a,b,e,f], ValidLabel V p := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨u,_,hu⟩ := classified_block_owner G V hthree hno [a,b,c,d] rfl
    (nodup_labels_of_points G a b c d h₁) hv₁ (by rwa [xorLabels_four])
  obtain ⟨v,_,hv⟩ := classified_block_owner G V hthree hno [a,b,e,f] rfl
    (nodup_labels_of_points G a b e f h₂) hv₂ (by rwa [xorLabels_four])
  have hne : a ≠ b := fun hab => h₁.1 (congrArg (point G) hab)
  have huv : u = v := by
    apply Classical.byContradiction
    intro hn
    exact hne (common_label_unique G hn a b ((hu a).mp (by simp)) ((hv a).mp (by simp))
      ((hu b).mp (by simp)) ((hv b).mp (by simp)))
  subst v
  have hcc := (hv c).mpr ((hu c).mp (by simp))
  have hdd := (hv d).mpr ((hu d).mp (by simp))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcc hdd
  simp only [FourDistinct] at h₁
  unfold SamePair
  grind

theorem graph_no_three_pair_representatives {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G) :
    ∀ a b c d e f : Vec n,
      encodedSupport G V a → encodedSupport G V b → encodedSupport G V c →
      encodedSupport G V d → encodedSupport G V e → encodedSupport G V f →
      a ≠ b → c ≠ d → e ≠ f →
      ¬ SamePair a b c d → ¬ SamePair a b e f → ¬ SamePair c d e f →
      plus a b = plus c d → plus a b = plus e f → False :=
  no_three_pair_representatives _ (graph_unique_plane_completion G V hthree hno)

#print axioms graph_unique_plane_completion
#print axioms graph_no_three_pair_representatives
end AffinePartitionPairGraph
