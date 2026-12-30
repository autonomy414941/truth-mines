module

public import TruthMines.Results.SparseFractions.Return

/-!
# Backward propagation and recurrent columns

For a recurrent space with diagonal symmetry, every recurring entrance
can be reversed. Thus arbitrarily late visits force membership on a
whole tail. The argument needs no bound on distances between returns
of the distinguishing columns.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {K I J : Type} [Field K] [Fintype J] [CharZero K]
  {Y : ℕ → Tensor J K} {a : ℕ → J → K} {W : Submodule K (Tensor J K)}

theorem frequent_column {A : Type} {b : ℕ → A} (hb : (Set.range b).Finite)
    {P : ℕ → Prop} (hp : ∃ᶠ n in atTop, P n) :
    ∃ t, ∃ᶠ n in atTop, b n = t ∧ P n := by
  obtain ⟨t,_,ht⟩ := (frequently_exists_finite hb (p := fun t n => b n = t ∧ P n)).mp
    (hp.mono fun n hn => ⟨b n,Set.mem_range_self n,rfl,hn⟩)
  exact ⟨t,ht⟩

private theorem reverse_entry (h : FreeGaps Y a) (hw : Least Y W)
    (hd : TorusStable (keeps W)) {t : J → K} (hr : Regular t) :
    ∀ᶠ n in atTop, a n = t → Y (n+1) ∈ W → Y n ∈ W := by
  by_cases hf : ∃ᶠ n in atTop, a n = t ∧ Y (n+1) ∈ W
  · have hc := (transport h hw hf).1
    have hu : pack (fun j => shock (-t j)) ∈ keeps W := by
      simpa only [neg_one_mul] using recover_column hr hd hc (-1)
    filter_upwards [h W t 1] with n hn he hy
    have hp := kept hu (hn he hy)
    simpa only [torus_one, pack_one, mul_one, mul_assoc (Y n), ← pack_mul,
      shock_cancel'] using hp
  · rw [not_frequently] at hf
    exact hf.mono fun _ hn he hy => (hn ⟨he,hy⟩).elim

private theorem persist (h : FreeGaps Y a) (ha : (Set.range a).Finite)
    (hr : ∀ n, Regular (a n)) (hw : Least Y W) (hd : TorusStable (keeps W)) :
    ∀ᶠ n in atTop, Y n ∈ W := by
  have he : ∀ᶠ n in atTop, Y (n+1) ∈ W → Y n ∈ W := by
    have hu : ∀ᶠ n in atTop, ∀ t ∈ Set.range a, a n = t → Y (n+1) ∈ W → Y n ∈ W := by
      rw [eventually_all_finite ha]
      rintro _ ⟨m,rfl⟩
      exact reverse_entry h hw hd (hr m)
    exact hu.mono fun n hn => hn (a n) (Set.mem_range_self n) rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,hm,hy⟩ := frequently_atTop.mp hw.often n
  induction m, hm using Nat.le_induction with
  | base => exact hy
  | succ k hk ih => exact ih (hN k (hn.trans hk) hy)

theorem recurrent (h : FreeGaps Y a) (ha : (Set.range a).Finite)
    (hr : ∀ n, Regular (a n)) :
    ∃ W : Submodule K (Tensor J K), Least Y W ∧ TorusStable (keeps W) ∧
      (∀ᶠ n in atTop, Y n ∈ W) ∧
      ∀ t, (∃ᶠ n in atTop, a n = t) → Crosses (keeps W) t := by
  obtain ⟨U,hU⟩ := least_exists K Y
  have hu : ∃ᶠ n in atTop, Y (n+1) ∈ U := by
    rw [frequently_atTop]
    intro n
    obtain ⟨m,hm,hy⟩ := frequently_atTop.mp hU.often (n+1)
    exact ⟨m-1,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨t,ht⟩ := frequent_column ha hu
  obtain ⟨W,hw,hd⟩ := (transport h hU ht).2
  have he := persist h ha hr hw hd
  refine ⟨W,hw,hd,he,fun s hs => ?_⟩
  exact (transport h hw (hs.and_eventually ((tendsto_add_atTop_nat 1).eventually he))).1

variable [Fintype I]

/-- Every linear relation on the tensors continues to hold when the
first eigenvector at each label is replaced by any vector (1,wᵢ).
One threshold works for all these vectors simultaneously. -/
theorem flexible (p : J → I) (b : ℕ → I → K) (h : FreeGaps Y (fun n => b n ∘ p))
    (hb : (Set.range b).Finite) (hr : ∀ n, Regular (b n))
    (ha : ∀ i, ∃ᶠ n in atTop, b n i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∃ᶠ n in atTop, b n i ≠ b n j)
    (f : Module.Dual K (Tensor J K)) (hf : ∀ᶠ n in atTop, f (Y n) = 0) :
    ∀ᶠ n in atTop, ∀ w : I → K, f (Y n * pack (fun j => 1 + lower (w (p j)))) = 0 := by
  have hb' : (Set.range (fun n => b n ∘ p)).Finite :=
    (hb.image (fun t => t ∘ p)).subset (by rintro _ ⟨n,rfl⟩; exact ⟨b n,⟨n,rfl⟩,rfl⟩)
  have hr' (n : ℕ) : Regular (b n ∘ p) :=
    ⟨fun j => (hr n).plus _,fun j => (hr n).minus _,fun i j => (hr n).separate _ _⟩
  obtain ⟨W,hw,hd,he,hc⟩ := recurrent h hb' hr'
  have sep : Separates (keeps W) p := by
    intro i j hij
    obtain ⟨t,ht⟩ := frequent_column hb (hs i j hij)
    obtain ⟨n,rfl,hn⟩ := ht.exists
    exact ⟨b n,hc _ (ht.mono fun m hm => by rw [hm.1]),fun he => hn ((hr n).separate i j he)⟩
  have act (i : I) : Active (keeps W) p i := by
    obtain ⟨t,ht⟩ := frequent_column hb (ha i)
    obtain ⟨n,rfl,hn⟩ := ht.exists
    exact ⟨b n,hc _ (ht.mono fun m hm => by rw [hm.1]),hn,(hr n).plus i,(hr n).minus i⟩
  have hl := hw.contained (LinearMap.ker f) (hw.often.and_eventually hf)
  exact he.mono fun n hn w => hl (kept (move hd sep act w) hn)

end TruthMines.SparseFractions
