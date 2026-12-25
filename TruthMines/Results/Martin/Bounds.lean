module

public import TruthMines.Results.Martin.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A uniform correlation inequality for positive shifts -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


variable {k : ℕ}

def shiftFreq (p : Path k × Freq) := push p.1 p.2
def good (p : Path k × Freq) := growing p.1 (topWord p.2)

theorem good_inj (S : Finset (Path k × Freq)) (h : ∀ p ∈ S, p.2.Nonempty) :
    InjOn (shiftFreq (k:=k)) (S.filter good : Set (Path k × Freq)) := by
  rintro ⟨i,d⟩ hi ⟨j,e⟩ hj he
  obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hi
  obtain ⟨he',hf⟩ := Finset.mem_filter.mp hj
  have ha := leading (h _ hd) hg
  have hb := leading (h _ he') hf
  change push i d = push j e at he
  change (idx (topWord (push i d)).2).toWord.head? = some (Sum.inl i.val,true) at ha
  rw [he] at ha
  have hij : i = j := Fin.ext (Sum.inl.inj (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).1)
  subst j
  exact Prod.ext rfl (push_inj _ he)

theorem bad_inj (S : Finset (Path k × Freq)) :
    InjOn Prod.snd (↑(S.filter fun p => ¬ good p) : Set (Path k × Freq)) := by
  rintro ⟨i,d⟩ hi ⟨j,e⟩ hj he
  change d = e at he
  subst e
  have ha := not_not.mp (show ¬ growing i (topWord d) from (Finset.mem_filter.mp hi).2)
  have hb := not_not.mp (show ¬ growing j (topWord d) from (Finset.mem_filter.mp hj).2)
  exact Prod.ext (Fin.ext (Sum.inl.inj (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).1)) rfl

theorem packed {ι : Type} {S : Finset ι} {f : ι → Freq} (hf : InjOn f ↑S)
    {B : Set X} (hb : MeasurableSet B) :
    ∑ i ∈ S, coeff B (f i) ^ 2 ≤ fair.real B := by
  rw [← Finset.sum_image (f:=fun d => coeff B d ^ 2) hf]
  exact bessel _ hb

theorem correlation (hk : k = 4096) (D : Finset Freq) (hd : ∀ d ∈ D, d.Nonempty)
    (a : Freq → ℝ) {B : Set X} (hb : MeasurableSet B) :
    (∑ i : Path k, ∑ d ∈ D, a d * coeff B (push i d)) ≤
      64 * (∑ d ∈ D, a d ^ 2) + 64 * fair.real B := by
  let S := (Finset.univ : Finset (Path k)) ×ˢ D
  let U := S.filter good
  let V := S.filter fun p => ¬ good p
  let f (p : Path k × Freq) := a p.2
  let g (p : Path k × Freq) := coeff B (shiftFreq p)
  have hs : ∀ p ∈ S, p.2.Nonempty := fun p hp => hd _ (Finset.mem_product.mp hp).2
  have hcard : (Fintype.card (Path k) : ℝ) = 4096 := by simp [Path,hk]
  have h₁ : ∑ p ∈ S, f p ^ 2 = 4096 * (∑ d ∈ D, a d ^ 2) := by
    unfold S f
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  have h₂ : ∑ p ∈ S, g p ^ 2 ≤ 4096 * fair.real B := by
    unfold S g shiftFreq
    rw [Finset.sum_product]
    refine le_trans (Finset.sum_le_sum (g:=fun _ => fair.real B)
      (fun i _ => packed (push_inj i).injOn hb)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  have h₃ : ∑ p ∈ U, g p ^ 2 ≤ fair.real B := packed (good_inj S hs) hb
  have h₄ : ∑ p ∈ V, f p ^ 2 ≤ ∑ d ∈ D, a d ^ 2 := by
    apply Finset.sum_le_sum_of_injOn Prod.snd (bad_inj S)
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  have bound : ∑ p ∈ S, f p * g p ≤
      ∑ p ∈ S, (f p ^ 2 + g p ^ 2 + 4096 * (if good p then g p ^ 2 else f p ^ 2)) / 128 := by
    apply Finset.sum_le_sum
    intro p _
    split
    · nlinarith [sq_nonneg (f p - 64 * g p),sq_nonneg (g p)]
    · nlinarith [sq_nonneg (64 * f p - g p),sq_nonneg (f p)]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_ite] at bound
  change _ ≤ ((_ + _) + 4096 * ((∑ p ∈ U, g p ^ 2) + (∑ p ∈ V, f p ^ 2))) / 128 at bound
  rw [← Finset.sum_product' _ D (fun (i : Path k) d => a d * coeff B (push i d))]
  change ∑ p ∈ S, f p * g p ≤ _
  linarith

end TruthMines.Results.Martin
