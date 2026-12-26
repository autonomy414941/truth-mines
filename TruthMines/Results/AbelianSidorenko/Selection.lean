module

public import TruthMines.Results.AbelianSidorenko.Labels
public import TruthMines.Results.AbelianSidorenko.Pinning
public import TruthMines.Results.AbelianSidorenko.RankLayer.Types

@[expose] public section

/-!
For each observed difference choose a distribution on the 66 corner
laws, with unused probability given to the inactive law. Multilinearity
then makes the weights of assignments exactly the partition functions
from the pinning argument, up to a common positive constant.
-/
open OAI.SidorenkoCounterexample Finset
noncomputable section
namespace AbelianSidorenko

abbrev Law := FiniteLaw (Activation ActCorner)
abbrev Role := ActCorner → ActCorner

def coeff (σ : Role) : ℝ :=
  activeCoefficient fun k => activationMoment (cornerLaw (σ k))

def mix (u : ActCorner → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ 1) : Law where
  weight a := (∑ i, u i * (cornerLaw i).weight a) +
    (1 - ∑ i, u i) * (inactiveLaw : Law).weight a
  nonneg a := add_nonneg (sum_nonneg fun i _ => mul_nonneg (hu i) ((cornerLaw i).nonneg a))
    (mul_nonneg (sub_nonneg.mpr hs) (inactiveLaw.nonneg a))
  total := by
    rw [sum_add_distrib, sum_comm, ← mul_sum, FiniteLaw.total]
    simp_rw [← mul_sum, FiniteLaw.total, mul_one]
    ring

variable {u : ActCorner → ℝ} {hu : ∀ i, 0 ≤ u i} {hs : ∑ i, u i ≤ 1}

private lemma mix_mean (f : Activation ActCorner → ℝ) (h : inactiveLaw.mean f = 0) :
    (mix u hu hs).mean f = ∑ i, u i * (cornerLaw i).mean f := by
  simp only [FiniteLaw.mean,mix,add_mul,sum_mul,mul_assoc,sum_add_distrib] at *
  rw [sum_comm, ← mul_sum, h, mul_zero, add_zero]
  simp_rw [mul_sum]

lemma mix_zero (α : Finset ActCorner) (hα : α ≠ ∅) :
    (mix u hu hs).mean (activationPhi α) = 0 := by
  rw [mix_mean _ (inactiveLaw_zero _ hα)]
  simp [cornerLaw_zero _ _ hα]

private lemma mix_active (α β : Finset ActCorner) (hα : α ≠ ∅) :
    activationMoment (mix u hu hs) α β = ∑ i, u i * activationMoment (cornerLaw i) α β := by
  apply mix_mean
  change activationMoment inactiveLaw α β = 0
  simp [inactiveLaw_moment,hα]

private lemma sum_labels {K : Type} [Fintype K] [DecidableEq K]
    {f g : (Fin 33 → Finset K) → ℝ} (h : ∀ α, (∀ e, α e ≠ ∅) → f α = g α) :
    ∑ α ∈ nonemptyLabels, f α = ∑ α ∈ nonemptyLabels, g α :=
  sum_congr rfl fun α hα => h α ((mem_nonemptyLabels α).mp hα)

lemma mixed_coeff (v : ActCorner → ActCorner → ℝ)
    (hv : ∀ k i, 0 ≤ v k i) (hb : ∀ k, ∑ i, v k i ≤ 1) :
    activeCoefficient (fun k => activationMoment (mix (v k) (hv k) (hb k))) =
      ∑ σ : Role, (∏ k, v k (σ k)) * coeff σ := by
  unfold coeff activeCoefficient
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_labels; intro α h
  unfold labelProduct
  simp_rw [mix_active _ _ (h _)]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib]

/-- Normalize all selection weights by one common denominator. -/
theorem select_law {G : Type} [AddCommGroup G] [Fintype G]
    (w : ActCorner → G → ℝ) (hw : ∀ i z, 0 ≤ w i z)
    (hc : ∑ σ, part (obs (G := G)) w σ * coeff σ < 0) :
    ∃ p : G → Law, (∀ z α, α ≠ ∅ → (p z).mean (activationPhi α) = 0) ∧
        averagedCoefficient FiniteLaw.uniform FiniteLaw.uniform (fun a b => p (a-b)) < 0 := by
  classical
  let M := 1 + ∑ z, ∑ i, w i z
  have hm : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _ _)
  let v (z : G) (i : ActCorner) := w i z / M
  have hv (z i) : 0 ≤ v z i := div_nonneg (hw i z) hm.le
  have hb (z) : ∑ i, v z i ≤ 1 := by
    unfold v
    rw [← sum_div, div_le_one hm]
    exact (single_le_sum (f := fun y => ∑ i, w i y)
      (fun _ _ => sum_nonneg fun _ _ => hw _ _) (mem_univ z)).trans
      (le_add_of_nonneg_left zero_le_one)
  let p (z : G) := mix (v z) (hv z) (hb z)
  refine ⟨p,fun _ _ h => mix_zero _ h,?_⟩
  let F (x : Draw G) := typedCoefficient (fun a b => p (a-b)) x.1 x.2
  have he (x : Draw G) : F x =
      (∑ σ : Role, (∏ k, w (σ k) (obs x k)) * coeff σ) / M ^ Fintype.card ActCorner := by
    change activeCoefficient (fun k => activationMoment (p (obs x k))) = _
    unfold p
    rw [mixed_coeff (fun k => v (obs x k)) (fun k => hv _) (fun k => hb _)]
    simp only [v, prod_div_distrib, prod_const, card_univ, sum_div, div_mul_eq_mul_div]
  have hsum : ∑ x, F x < 0 := by
    simp_rw [he]
    rw [← sum_div,sum_comm]
    unfold part at hc
    simp_rw [sum_mul] at hc
    exact div_neg_of_neg_of_pos hc (pow_pos hm _)
  change (typeMapLaw FiniteLaw.uniform FiniteLaw.uniform).mean F < 0
  rw [typeMapLaw, FiniteLaw.mean_prod]
  simp_rw [FiniteLaw.independent_uniform_mean]
  rw [← uniformMean_prod F, uniformMean]
  exact div_neg_of_neg_of_pos hsum (by positivity)


lemma untranspose {T G : Type} [Fintype T] [DecidableEq T] [AddCommGroup G] [Fintype G]
    (w : ActCorner → (T → G) → ℝ) (σ : Role) :
    part (obs (G := T → G)) w σ =
    part (fun x : T → Draw G => fun i t => obs (x t) i) w σ :=
  Fintype.sum_equiv (coordinateArrayEquiv (I := Fin 13) (J := Fin 22) (K := T) (A := G) (B := G))
    _ _ fun _ => rfl

lemma negative_selection :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (p : G → Law),
      (∀ z : G, -z = z) ∧ (∀ z α, α ≠ ∅ → (p z).mean (activationPhi α) = 0) ∧
        averagedCoefficient FiniteLaw.uniform FiniteLaw.uniform (fun a b => p (a-b)) < 0 := by
  classical
  have hc : coeff id < 0 := by
    unfold coeff
    rw [show (fun k => activationMoment (cornerLaw (id k))) =
        (fun k => activationMoment (cornerLaw k)) from rfl, identity_activeCoefficient]
    norm_num
  obtain ⟨I, instF, instD, n, w, hw, hn⟩ := pin obs basisDraw distinct_tags rigid_tags coeff hc
  let Tags := I → Bits
  let : Fintype Tags := inferInstanceAs (Fintype (I → Bits))
  let : Fintype (Fin n → Tags) := inferInstance
  let Z := part (obs (G := Tags)) w
  have he (σ : Role) : Z σ = part (fun x : I → Draw Bits => fun i t => obs (x t) i) w σ :=
    untranspose w σ
  let W (e : ActCorner) (z : Fin n → Tags) := ∏ t, w e (z t)
  have he' (σ : Role) : part (obs (G := Fin n → Tags)) W σ = Z σ ^ n := by
    rw [untranspose W, tensor_part obs (fun _ : Fin n => w)]
    simp [Z]
  obtain ⟨p,hp',hneg⟩ := select_law W (fun _ _ => prod_nonneg fun _ _ => hw _ _)
    (by simp_rw [he', he]; exact hn)
  exact ⟨Fin n → Tags, inferInstance, inferInstance, p, fun z =>
    funext fun _ => funext fun _ => bit_neg _, hp', hneg⟩

end AbelianSidorenko
