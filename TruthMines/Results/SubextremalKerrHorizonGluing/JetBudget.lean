module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullWeights

/-!
# A differential algebra for the characteristic jet filtration
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

def GermEq (P : Patch) (f g : Field X) :=
  ∀ᶠ q in P.near X, f q.1 =ᶠ[𝓝 q.2] g q.1

def Regular (P : Patch) (f : Field X) :=
  ∀ᶠ q in P.near X, ∀ᶠ z in 𝓝 q.2, DifferentiableAt ℝ (f q.1) z

/-- Up to the indicated jet depth every trace has the order given by its
lower indices. Only a neighborhood of each point of the face is used. -/
def Budget (P : Patch) (s : ℕ) : ℕ → ℤ → Field X → Prop
  | 0, a, f => Order P s a f
  | n+1, a, f => Order P s a f ∧ Regular P f ∧
      ∀ i, Budget P s n (a+wt i) (partialField i f)

omit [NormedSpace ℝ X] in
lemma Regular.diff (hf : Regular P f) : Diff P f :=
  hf.mono fun _ h => h.self_of_nhds

omit [NormedSpace ℝ X] in
lemma GermEq.derive (h : GermEq P f g) (i : Fin 4) :
    GermEq P (partialField i f) (partialField i g) := by
  filter_upwards [h] with q hq
  filter_upwards [hq.eventuallyEq_nhds] with z hz
  exact congrArg (fun A : Vec4 →L[ℝ] ℝ => A (basisVec4 i)) hz.fderiv_eq

namespace Budget

lemma mk (h : Order P s a f) (hr : Regular P f)
    (hd : ∀ i, Budget P s n (a+wt i) (partialField i f)) : Budget P s (n+1) a f :=
  ⟨h,hr,hd⟩

lemma order (hf : Budget P s n a f) : Order P s a f := by
  cases n with
  | zero => exact hf
  | succ _ => exact hf.1

lemma regular (hf : Budget P s (n+1) a f) : Regular P f := hf.2.1

lemma derive (hf : Budget P s (n+1) a f) (i : Fin 4) :
    Budget P s n (a+wt i) (partialField i f) := hf.2.2 i

lemma truncate (hf : Budget P s (n+1) a f) : Budget P s n a f := by
  induction n generalizing a f with
  | zero => exact hf.order
  | succ _ ih => exact mk hf.order hf.regular fun i => ih (hf.derive i)

lemma congr (hf : Budget P s n a f) (he : GermEq P f g) : Budget P s n a g := by
  have ho := hf.order.congr (he.mono fun _ h => h.self_of_nhds)
  induction n generalizing a f g with
  | zero => exact ho
  | succ _ ih =>
    refine mk ho ?_ (fun i => ih (hf.derive i) (he.derive i)
      ((hf.derive i).order.congr ((he.derive i).mono fun _ h => h.self_of_nhds)))
    filter_upwards [he,hf.regular] with q h d
    filter_upwards [h.eventuallyEq_nhds,d] with z hz dz
    exact dz.congr_of_eventuallyEq hz.symm

lemma add (hf : Budget P s n a f) (hg : Budget P s n a g) :
    Budget P s n a (fun x z => f x z + g x z) := by
  induction n generalizing a f g with
  | zero => exact hf.order.add hg.order
  | succ _ ih =>
    refine mk (hf.order.add hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.add v
    · intro i
      apply (ih (hf.derive i) (hg.derive i)).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_add u v i).symm

lemma sub (hf : Budget P s n a f) (hg : Budget P s n a g) :
    Budget P s n a (fun x z => f x z - g x z) := by
  induction n generalizing a f g with
  | zero => exact hf.order.sub hg.order
  | succ _ ih =>
    refine mk (hf.order.sub hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.sub v
    · intro i
      apply (ih (hf.derive i) (hg.derive i)).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_sub u v i).symm

lemma mul (hf : Budget P s n a f) (hg : Budget P s n b g) :
    Budget P s n (a+b) (fun x z => f x z * g x z) := by
  induction n generalizing a b f g with
  | zero => exact hf.order.mul hg.order
  | succ _ ih =>
    refine mk (hf.order.mul hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.mul v
    · intro i
      have h₁ := ih (hf.derive i) hg.truncate
      have h₂ := ih hf.truncate (hg.derive i)
      rw [add_right_comm a (wt i) b] at h₁
      rw [← add_assoc] at h₂
      apply (h₁.add h₂).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_mul u v i).symm

end Budget

end TruthMines.SubextremalKerrHorizonGluing.Collar
