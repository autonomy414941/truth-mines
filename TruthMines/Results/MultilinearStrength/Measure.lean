module

public import TruthMines.Results.MultilinearStrength.Balanced

/-! Force the xz factors to vanish while choosing z. For each xy term
a single scalar equation kills the sum over three x samples. The third
cut can require all nine equations per term. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

theorem Cover.zero_sum (C : Cover I K) (x y z w : Triple (Space I K))
    (hx : ∀ j, x j ∈ C.X) (hy : ∀ j, y j ∈ C.Y)
    (hz : ∀ k, z k ∈ C.Z) (hw : ∀ k, w k ∈ C.U)
    (he : ∀ i, ∑ j, C.xy i (x j) (y j) = 0)
    (hf : ∀ j k i, C.xz i (x j) (z k) = 0)
    (hg : ∀ j k i, C.yz i (y j) (z k) = 0) :
    (∑ j, ∑ k, tensor (x j) (y j) (z k) (w k)) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have h (j : Fin 3) : tensor (x j) (y j) (z k) (w k) =
      ∑ i, C.xy i (x j) (y j) * C.zw i (z k) (w k) := by
    rw [C.eqn _ (hx j) _ (hy j) _ (hz k) _ (hw k)]
    simp [Pairs.val,hf,hg]
  simp only [h]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by rw [← sum_mul,he i,zero_mul]

theorem Cover.choose_y (C : Cover I K) (x z : Triple (Space I K)) :
    ∃ Y : Submodule K (Triple (Space I K)),
      3 * finrank K C.Y ≤ finrank K Y + C.e + 9 * C.g ∧
      (∀ y ∈ Y, ∀ j, y j ∈ C.Y) ∧
      (∀ y ∈ Y, ∀ i, ∑ j, C.xy i (x j) (y j) = 0) ∧
      ∀ y ∈ Y, ∀ j k i, C.yz i (y j) (z k) = 0 := by
  let a (i : Fin C.e) : Triple (Space I K) →ₗ[K] K :=
    ∑ j, (C.xy i (x j)).comp (proj j)
  let b (p : Fin 3 × Fin 3 × Fin C.g) : Triple (Space I K) →ₗ[K] K :=
    ((C.yz p.2.2).flip (z p.2.1)).comp (proj p.1)
  obtain ⟨Y,hy,he,hd⟩ := eqns (triples C.Y) a
  obtain ⟨U,hu,hg,hc⟩ := eqns Y b
  rw [triple_dim,Fintype.card_fin] at hd
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  refine ⟨U,by omega,fun y h j => hy (hu h) j (Set.mem_univ _),?_,?_⟩
  · intro y h i
    simpa [a,LinearMap.sum_apply] using he y (hu h) i
  exact fun y h j k i => hg y h (j,k,i)

theorem Cover.flatten [Infinite K] [NeZero (2 : K)] (C : Cover I K) :
    24 * Fintype.card I ≤ 3 * codim C.X + 6 * codim C.Y +
      3 * codim C.Z + 6 * codim C.U + 2 * C.e + 9 * C.f + 18 * C.g := by
  obtain ⟨x,hx,hr⟩ := choose_samples C.X
  obtain ⟨Z,hz,hf,hd⟩ := eqns C.Z (fun p : Fin 3 × Fin C.f => C.xz p.2 (x p.1))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
  obtain ⟨z,ht,hs⟩ := choose_samples Z
  obtain ⟨Y,hy,h₁,h₂,h₃⟩ := C.choose_y x z
  have he := balanced_bound x z Y (triples C.U) (fun y h w hw =>
    C.zero_sum x y z w hx (h₁ y h) (fun k => hz (ht k))
      (fun k => hw k (Set.mem_univ _)) (h₂ y h)
      (fun j k i => hf _ (ht k) (j,i)) (h₃ y h))
  rw [triple_dim] at he
  have ha := size C.X
  have hb := size C.Y
  have hc := size C.Z
  have hu := size C.U
  omega

end
end TruthMines.Results.MultilinearStrength
