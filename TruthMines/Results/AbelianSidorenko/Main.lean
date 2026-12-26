module

public import TruthMines.Results.AbelianSidorenko.Selection

@[expose] public section

/-!
# Failure of the Sidorenko inequality on finite abelian groups

The auxiliary types are elements of a binary vector space, and the law
used at a pair of vertices is determined by their difference. The other
coordinates are symmetric matrices over a common odd prime field. The
even rank in the matrix construction ensures invariance under negation.
-/

open OAI.SidorenkoCounterexample Finset Filter Topology
noncomputable section
namespace AbelianSidorenko

private lemma uniform_prod {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (FiniteLaw.uniform : FiniteLaw A).prod (FiniteLaw.uniform : FiniteLaw B) =
      FiniteLaw.uniform := by
  unfold FiniteLaw.prod FiniteLaw.uniform
  congr 1
  funext x
  simp [Fintype.card_prod, mul_comm]

/-- The normalized incidence count, with independent uniform vertex labels. -/
def density {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℝ) : ℝ :=
  uniformMean fun x : Draw G => ∏ k, f (obs x k)

lemma density_eq {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℝ) :
    density f = (∑ x : Fin 13 → G, ∑ y : Fin 22 → G,
      ∏ j : Fin 22, ∏ i ∈ faces j, f (x i - y j)) / (Fintype.card G : ℝ)^35 := by
  have he (x : Fin 13 → G) (y : Fin 22 → G) :
      (∏ k : ActCorner, f (obs (x,y) k)) =
      ∏ j, ∏ i ∈ faces j, f (x i - y j) := by
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    have hf : univ.image (faceVertex j) = faces j := by
      ext i
      exact ⟨fun hi => by
        obtain ⟨k,_,rfl⟩ := mem_image.mp hi
        exact faceVertex_mem j k, fun hi => by
          obtain ⟨k,rfl⟩ := faceVertex_surj _ _ hi
          exact mem_image_of_mem _ (mem_univ _)⟩
    rw [← hf, prod_image (faceVertex_injective j).injOn]
    exact prod_congr rfl fun _ _ => rfl
  unfold density uniformMean
  rw [Fintype.sum_prod_type]
  simp only [he, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, ← pow_add]

private lemma literal_sum {G : Type} [Fintype G] [AddCommGroup G]
    (W : G → G → ℝ) (hd : ∀ a b, W a b = W (a-b) 0)
    (ht : bipartiteMoment FiniteLaw.uniform FiniteLaw.uniform W < 1) :
    (∑ x : Fin 13 → G, ∑ y : Fin 22 → G,
      ∏ j : Fin 22, ∏ i ∈ faces j, W (x i - y j) 0) < (Fintype.card G : ℝ)^35 := by
  unfold bipartiteMoment at ht
  simp_rw [FiniteLaw.independent_uniform_mean] at ht
  have ht' : density (fun x => W x 0) < 1 := by
    refine lt_of_eq_of_lt ?_ ht
    rw [density, uniformMean_prod]
    exact uniformMean_congr fun _ => uniformMean_congr fun _ =>
      prod_congr rfl fun _ _ => (hd _ _).symm
  rw [density_eq] at ht'
  simpa only [one_mul] using (div_lt_iff₀ (by positivity)).mp ht'

private lemma difference {G : Type} [Fintype G] [AddCommGroup G]
    (p : G → Law) (r : ℕ) (q : OddPrime)
    (x y : G × (ActCorner → SymMatrix (ZMod q.val) (2*r))) :
    typedMatrixKernel r (fun a b => p (a-b)) x y =
      typedMatrixKernel r (fun a b => p (a-b)) (x-y) 0 := by
  simp only [typedMatrixKernel, Prod.fst_sub, Prod.fst_zero, sub_zero, Prod.snd_sub, Prod.snd_zero]
  apply FiniteLaw.mean_congr
  intro z
  simp [sampleMatrixKernel]

/-- Sidorenko's inequality fails even for symmetric convolution kernels on finite
abelian groups. The pattern is the 13-point, 22-face incidence graph of family 161. -/
theorem exists_abelian_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : G → ℝ),
      (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
      (∑ x, f x) = (Fintype.card G : ℝ) ∧
      (∑ x : Fin 13 → G, ∑ y : Fin 22 → G,
        ∏ j : Fin 22, ∏ i ∈ faces j, f (x i - y j)) < (Fintype.card G : ℝ) ^ 35 := by
  obtain ⟨A, hA, fA, p, hneg, hz, hc⟩ := negative_selection
  let r := singularTailThreshold + 1
  have hl : singularTailThreshold ≤ 2*(2*r) := by unfold r; omega
  let P (a b : A) := p (a-b)
  have ht := typedMatrixKernel_tendsto r hl FiniteLaw.uniform FiniteLaw.uniform P
    (fun a b => hz (a-b))
  obtain ⟨q,hq⟩ := (ht.eventually (gt_mem_nhds (show 1 +
      averagedCoefficient FiniteLaw.uniform FiniteLaw.uniform P < 1 from
        add_lt_of_neg_right 1 hc))).exists
  let G := A × (ActCorner → SymMatrix (ZMod q.val) (2*(2*r)))
  let W : G → G → ℝ := typedMatrixKernel (2*r) P
  have hd (x y : G) : W x y = W (x-y) 0 := difference p _ q x y
  have hsym (x y : G) : W x y = W y x := by
    have e : y.1 - x.1 = x.1 - y.1 := (neg_sub x.1 y.1).symm.trans (hneg _)
    change activationMatrixKernel (2*r) (p (x.1-y.1)) x.2 y.2 =
      activationMatrixKernel (2*r) (p (y.1-x.1)) y.2 x.2
    rw [e, activationMatrixKernel_symm]
  refine ⟨G, inferInstance, inferInstance, fun x => W x 0,
    fun x => typedMatrixKernel_nonneg _ _ _ _, ?_, ?_, ?_⟩
  · intro x
    simpa using (hd 0 x).symm.trans (hsym 0 x)
  · have hm := typedMatrixKernel_mean (F := ZMod q.val) (2*r)
      (by unfold r; omega) (by simpa only [ZMod.ringChar_zmod_n] using q.property.2)
      FiniteLaw.uniform FiniteLaw.uniform P
    rw [typedMatrixLaw, uniform_prod] at hm
    change kernelMean FiniteLaw.uniform FiniteLaw.uniform W = 1 at hm
    unfold kernelMean at hm
    rw [FiniteLaw.mean_swap] at hm
    have hy (y : G) : FiniteLaw.uniform.mean (fun x => W x y) =
        uniformMean (fun x => W x 0) := by
      rw [FiniteLaw.mean_uniform, ← uniformMean_sub_right y (fun x => W x 0)]
      exact uniformMean_congr (fun x => hd x y)
    simp_rw [hy, FiniteLaw.mean_const] at hm
    exact (div_eq_one_iff_eq (by positivity)).mp hm
  · rw [typedMatrixLaw, uniform_prod] at hq
    exact literal_sum W hd hq

end AbelianSidorenko
