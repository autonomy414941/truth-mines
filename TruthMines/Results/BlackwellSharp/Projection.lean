module

public import TruthMines.Results.BlackwellSharp.Tickets
public import TruthMines.Results.BlackwellSharp.Bins

/-!
# Projecting a uniform source

A projected protocol works on the finer source if the projected edge
is uniform and the two projections are local. To keep the information
gain when finishing the finer source, check a further fibre condition.
For each terminal and each original observation one must still have
all projected edges incident to the projected observation, with the
same multiplicity. We certify this by explicit injections.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω Γ X Y A B : Type} [Fintype Ω] [Fintype Γ]
  {ρ : Ω → Γ} {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}

def Spans (ρ : Ω → Γ) := ∀ u v, ∃ f : Ω → Ω, Function.Injective f ∧
  ∀ z, ρ z = u → ρ (f z) = v

def Full (ρ : Ω → Γ) (x : Ω → X) (a : Γ → A) :=
  Local x (a ∘ ρ) ∧ ∀ w v, a v = a (ρ w) → ∃ f : Ω → Ω, Function.Injective f ∧
    ∀ z, x z = x w → ρ z = ρ w → x (f z) = x w ∧ ρ (f z) = v

omit [Fintype Γ] in
theorem count_move (u v : Γ) (f : Ω → Ω) (hf : Function.Injective f)
    (h : ∀ z, ρ z = u → ρ (f z) = v) : count ρ u ≤ count ρ v := by
  apply card_le_card_of_injOn f _ hf.injOn
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,h z (mem_filter.mp hz).2⟩

omit [Fintype Γ] in
theorem Spans.count_eq (h : Spans ρ) (u v : Γ) : count ρ u = count ρ v := by
  obtain ⟨f,hf,h₁⟩ := h u v
  obtain ⟨g,hg,h₂⟩ := h v u
  exact le_antisymm (count_move u v f hf h₁) (count_move v u g hg h₂)

variable [Nonempty Ω] [Nonempty Γ]

theorem uniform_count (h : ∀ u v, count ρ u = count ρ v) : Uniform ρ := by
  let v : Γ := Classical.arbitrary _
  let z := portion (fun w ↦ ρ w = v)
  have he (u : Γ) : portion (fun w ↦ ρ w = u) = z := by
    unfold z
    rw [portion_count,portion_count,h _ v]
  have hs := portion_sum ρ
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hs
  intro g
  rw [← show avg (g ∘ ρ) = avg (fun w ↦ g (ρ w)) from rfl,← portion_average,Fintype.expect_eq_sum_div_card]
  simp_rw [he,← mul_sum]
  rw [eq_div_iff (mass_pos Γ).ne']
  change z * (∑ i, g i) * (Fintype.card Γ:ℝ) = _
  linear_combination (∑ i, g i) * hs

theorem Spans.block_uniform (h : Spans ρ) (n : ℕ) : Uniform (block n ρ) := by
  apply uniform_count
  intro u v
  rw [count_block,count_block]
  exact prod_congr rfl fun _ _ ↦ h.count_eq _ _

omit [Nonempty Ω] [Nonempty Γ] in
theorem Full.multiplicity (h : Full ρ x a) (w : Ω) :
    count a (a (ρ w)) * count (both x ρ) (both x ρ w) ≤ count x (x w) := by
  have he : ∑ v, count (both x ρ) (x w,v) = count x (x w) := by
    have hh := sum_fiberwise ({z | x z = x w} : Finset Ω) ρ (fun _ ↦ (1:ℕ))
    simpa [filter_filter,count,both] using hh
  rw [← he]
  change #{v | a v = a (ρ w)} * _ ≤ _
  rw [← Nat.nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {v | a v = a (ρ w)}) (fun _ _ _ ↦ Nat.zero_le _))
  apply sum_le_sum
  intro v hv
  obtain ⟨f,hf,hm⟩ := h.2 w v (mem_filter.mp hv).2
  exact count_move (ρ := both x ρ) _ _ f hf
    (fun z hz ↦ Prod.ext (hm z (congrArg Prod.fst hz) (congrArg Prod.snd hz)).1
      (hm z (congrArg Prod.fst hz) (congrArg Prod.snd hz)).2)

theorem Full.information (h : Full ρ x a) (hp : Spans ρ) :
    avg (logCount a) + avg (logCount (both x ρ)) ≤ avg (logCount x) := by
  rw [← uniform_count hp.count_eq (logCount a),← avg_add]
  apply avg_mono
  intro w
  rw [logCount,logCount,logCount,← log_mul (count_pos _ _).ne' (count_pos _ _).ne']
  exact log_le_log (mul_pos (count_pos _ _) (count_pos _ _)) (by exact_mod_cast h.multiplicity w)

theorem Use.project [Fintype X] [Fintype Y] {P : Point} {Z : Ticket} {t : ℝ}
    (h : Use Z P a b t) (hj : Joint x y) (hp : Spans ρ) (hx : Full ρ x a) (hy : Full ρ y b) :
    Use Z P x y t := by
  obtain ⟨p,hp'⟩ := hx.1.factor
  obtain ⟨q,hq'⟩ := hy.1.factor
  have hj' : Joint (both x ρ) (both y ρ) := fun _ _ e ↦ hj (Prod.ext
    (congrArg (fun z ↦ z.1.1) e) (congrArg (fun z ↦ z.2.1) e))
  unfold Use Gain Finish at h ⊢
  have hh := (h.pull hp.block_uniform).pre (c := fun n ↦ block n x) (d := fun n ↦ block n y)
    (fun _ z ↦ p ∘ z) (fun _ z ↦ q ∘ z)
    (fun _ w ↦ funext fun i ↦ hp' (w i)) (fun _ w ↦ funext fun i ↦ hq' (w i))
  have hh' := hh.post (c := fun n ↦ block n (both x ρ)) (d := fun n ↦ block n (both y ρ))
    (fun _ z u i ↦ (z i,u i)) (fun _ z u i ↦ (z i,u i)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (hh'.trans (finish_direct P hj')).mono (by simp)
    (by linarith [hy.information hp]) (by linarith [hx.information hp])

end TruthMines.BMC.Corner.Sharp
