module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetOperations

/-!
# Ricci losses by tensor contraction, without coordinate expansion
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

structure Tensor (P : Patch) (s n : ℕ) (G : X → Sym2Field4) : Prop where
  metric : ∀ i j : Fin 4, Budget P s n (wt i + wt j - 2) (fun x z => G x z i j)
  cometric : ∀ i j : Fin 4, Budget P s n (2 - wt i - wt j) (fun x z => (G x z)⁻¹ i j)

variable {G : X → Sym2Field4}

lemma Budget.as_weight (hf : Budget P s n a f) (h : a = b) : Budget P s n b f :=
  h ▸ hf

lemma Tensor.christoffel (h : Tensor P s (n+1) G) (l i j : Fin 4) :
    Budget P s n (wt i + wt j - wt l) (fun x z => christoffel4 (G x) z l i j) := by
  unfold christoffel4
  apply Budget.scale
  apply Budget.sum
  intro k
  have h₁ := (h.metric j k).derive i
  have h₂ := ((h.metric i k).derive j).as_weight
    (b := wt j + wt k - 2 + wt i) (by omega)
  have h₃ := ((h.metric i j).derive k).as_weight
    (b := wt j + wt k - 2 + wt i) (by omega)
  exact (h.cometric l k).truncate.mul_as ((h₁.add h₂).sub h₃) (by omega)

lemma Tensor.riemann (h : Tensor P s (n+2) G) (l k i j : Fin 4) :
    Budget P s n (wt k + wt i + wt j - wt l) (fun x z => riemann4 (G x) z l k i j) := by
  have hd₁ := ((h.christoffel l j k).derive i).as_weight
    (b := wt k + wt i + wt j - wt l) (by omega)
  have hd₂ := ((h.christoffel l i k).derive j).as_weight
    (b := wt k + wt i + wt j - wt l) (by omega)
  unfold riemann4
  refine (hd₁.sub hd₂).add ?_
  apply Budget.sum
  intro p
  exact ((h.christoffel l i p).truncate.mul_as (h.christoffel p j k).truncate
    (b := wt j + wt k - wt p) (c := wt k + wt i + wt j - wt l) (by omega)).sub
    ((h.christoffel l j p).truncate.mul_as (h.christoffel p i k).truncate (by omega))

theorem Tensor.ricci (h : Tensor P s (n+2) G) (i j : Fin 4) :
    Budget P s n (wt i + wt j) (fun x z => ricci4 (G x) z i j) := by
  unfold ricci4
  apply Budget.sum
  intro l
  exact (h.riemann l i l j).as_weight (by omega)

end TruthMines.SubextremalKerrHorizonGluing.Collar
