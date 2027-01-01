module

public import TruthMines.Results.DyadicFractions.Movement
public import TruthMines.Results.DyadicFractions.Reversal

/-!
# Free terminal directions despite arbitrarily rare distinctions

A fixed linear relation recurring on an unbounded subsequence is
satisfied on the whole tail with every terminal direction. No upper
bound is needed on return times of the masks.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

variable {z : ℕ → K} {Y : ℕ → Tensor J K} {a : ℕ → J → Prop} {B : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem pairing_exists (f : Module.Dual K (Tensor J K)) :
    ∃ F : Coord J → K[X], ∀ W x, pairing (entries W) F x = f W := by
  refine ⟨fun v => Polynomial.C (f (Matrix.single v.1 v.2 1)),fun W x => ?_⟩
  have he : ∑ v : Coord J, entries W v • Matrix.single v.1 v.2 (1:K) = W := by
    simpa only [entries,Fintype.sum_prod_type,Matrix.smul_single,smul_eq_mul,mul_one] using
      (Matrix.matrix_eq_sum_single W).symm
  simpa only [map_sum,map_smul,smul_eq_mul,pairing,Polynomial.eval_C] using congrArg f he

theorem Evolution.allows (h : Evolution t z Y a) (hs : Shortens z (entries ∘ Y) B)
    (hm : MaximalRank z (entries ∘ Y) r) (ho : P ∈ orbit z Y r) (hp : Reduced H (listOf P))
    (hr : Repeats z (entries ∘ Y) H) :
    ∀ᶠ n in atTop, ∀ A, (∃ᶠ m in atTop, a m = A) →
      ∀ x s, act A (raise x s) ∈ SparseFractions.keeps (solutions (atX H (z n))) := by
  have hv := h.persist hs hm ho hp hr
  obtain ⟨d,hd,hf⟩ := hp.factor
  filter_upwards [hs.avoids d hd] with n hn A ha x s
  have he : Entrance z Y a H A :=
    ha.and_eventually ((tendsto_add_atTop_nat 1).eventually hv)
  apply (represents_at hf (z n)).preserves hn hp.unit
  intro o
  have hh := h.fixes hs hm ho hp he (z n) o x s
  convert hh using 1
  congr 1; exact Subsingleton.elim _ _

variable {I : Type} [Fintype I] {p : J → I} {m : ℕ → I → Prop}

theorem Evolution.free (h : Evolution t z Y (fun n => m n ∘ p)) (hs : Shortens z (entries ∘ Y) B)
    (ha : ∀ i, ∃ᶠ n in atTop, m n i)
    (he : ∀ i j, i ≠ j → ∃ᶠ n in atTop, m n i ≠ m n j)
    (f : Module.Dual K (Tensor J K)) (hf : ∃ᶠ n in atTop, f (Y n) = 0) :
    ∀ᶠ n in atTop, ∀ w : I → K, f (Y n * pack (fun j => 1 + lower (w (p j)))) = 0 := by
  obtain ⟨r,G,hm,hg⟩ := maximal_exists z (entries ∘ Y)
  obtain ⟨P,ho⟩ := h.nonempty hg
  obtain ⟨H,hr,hp⟩ := ho.2
  have hv := h.persist hs hm ho hp hr
  obtain ⟨F,hF⟩ := pairing_exists f
  obtain ⟨c,hc⟩ := hr.1
  have hfr : ∃ᶠ n in atTop, Null (atX H (z n)) ((entries ∘ Y) n) ∧
      pairing ((entries ∘ Y) n) F (z n) = 0 :=
    (hf.and_eventually hv).mono fun n hn => ⟨hn.2,(hF _ _).trans hn.1⟩
  filter_upwards [hv,h.allows hs hm ho hp hr,hs.avoids _ hc] with n hn hu hz w
  let S := SparseFractions.keeps (solutions (atX H (z n)))
  have ht (A : I → Prop) (hA : ∃ᶠ n in atTop, m n = A) : Allows S p A :=
    hu _ (hA.mono fun _ hx => by rw [hx])
  have hg' (i : I) : ∃ A, Allows S p A ∧ A i := by
    obtain ⟨A,hA⟩ := frequent_column (Set.toFinite (Set.range m)) (ha i)
    obtain ⟨k,hk,hk'⟩ := hA.exists
    exact ⟨A,ht _ (hA.mono fun _ h => h.1),hk ▸ hk'⟩
  have hl (i j : I) (hij : i ≠ j) : ∃ A, Allows S p A ∧ A i ≠ A j := by
    obtain ⟨A,hA⟩ := frequent_column (Set.toFinite (Set.range m)) (he i j hij)
    obtain ⟨k,hk,hk'⟩ := hA.exists
    exact ⟨A,ht _ (hA.mono fun _ h => h.1),hk ▸ hk'⟩
  rw [← hF _ (z n)]
  exact hm.includes hc hfr hz (kept (movement hg' hl w)
    (show Y n ∈ solutions (atX H (z n)) from hn))

end TruthMines.DyadicFractions
