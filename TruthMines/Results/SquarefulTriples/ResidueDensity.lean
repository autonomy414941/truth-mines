module

public import TruthMines.Results.SquarefulTriples.PlanarResidue
public import TruthMines.Results.SquarefulTriples.FiberSum

/-!
# Multiplicativity and geometric interpretation of residue densities
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

def ModDensity (m : ℕ) (P : Dir → Prop) (δ : ℝ) :=
  ∃ S : Finset (ClassPair m), (#S : ℝ) = δ*m^2 ∧ ∀ w, P w ↔ reduce m w ∈ S

namespace ModDensity

variable {m n : ℕ} {P Q : Dir → Prop} {δ γ : ℝ}

lemma congr (h : ModDensity m P δ) (he : ∀ w, P w ↔ Q w) : ModDensity m Q δ :=
  (funext fun w => propext (he w) : P = Q) ▸ h

lemma one : ModDensity 1 (fun _ => True) 1 := by
  refine ⟨{(0,0)},by simp,?_⟩
  intro w
  rw [mem_singleton]
  exact iff_of_true trivial (Subsingleton.elim _ _)

def crtPair (h : m.Coprime n) : ClassPair (m*n) ≃ ClassPair m × ClassPair n :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm _ _ _ _)

lemma crt_reduce (h : m.Coprime n) (w : Dir) :
    crtPair h (reduce (m*n) w) = (reduce m w,reduce n w) := by
  have he (x : ℤ) : (ZMod.chineseRemainder h) (x : ZMod (m*n)) =
      ((x : ZMod m),(x : ZMod n)) := map_intCast _ _
  change (Equiv.prodProdProdComm (ZMod m) (ZMod n) (ZMod m) (ZMod n))
    ((ZMod.chineseRemainder h) (w.1 : ZMod (m*n)),
      (ZMod.chineseRemainder h) (w.2 : ZMod (m*n))) = _
  rw [he,he]
  rfl

theorem mul (h : ModDensity m P δ) (k : ModDensity n Q γ) (hc : m.Coprime n) :
    ModDensity (m*n) (fun w => P w ∧ Q w) (δ*γ) := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨T,ht,hT⟩ := k
  refine ⟨(S ×ˢ T).map (crtPair hc).symm.toEmbedding,?_,?_⟩
  · rw [card_map,card_product,Nat.cast_mul,hs,ht,Nat.cast_mul]
    ring
  · intro w
    rw [mem_map_equiv,Equiv.symm_symm,crt_reduce,mem_product]
    exact and_congr (hS w) (hT w)

open Planar

theorem disk (h : ModDensity m P δ) (hm : 0 < m) (b : PlaneBasis) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      (({w | P w ∧ ‖place b w‖ ≤ n*r} : Set Dir).ncard : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ * (r^2 * π / |Complex.basisOneI.det b|))) := by
  obtain ⟨S,hs,hS⟩ := h
  let A (n : ℕ) := {w | P w ∧ ‖place b w‖ ≤ n*r}
  have eq (n : ℕ) (i) (hi : i ∈ S) :
      slice (A n) (reduce m) i = sector b i (n*r) := by
    ext w
    change (P w ∧ _) ∧ reduce m w = i ↔ reduce m w = i ∧ _
    rw [hS]
    constructor
    · exact fun ⟨⟨_,he⟩,hx⟩ => ⟨hx,he⟩
    · exact fun ⟨hx,he⟩ => ⟨⟨hx ▸ hi,he⟩,hx⟩
  have length (n : ℕ) : (A n).ncard = ∑ i ∈ S, (sector b i (n*r)).ncard := by
    refine (sum_slices (g := reduce m) (S := A n) (t := S)
      (fun w hw => (hS w).mp hw.1) ?_).2.trans (sum_congr rfl fun i hi => by rw [eq n i hi])
    intro i hi
    rw [eq n i hi]
    exact (finite_disk b _).subset fun _ hw => hw.2
  have ht := tendsto_finsetSum S (fun i _ => sector_limit b i hm hr)
  rw [sum_const,nsmul_eq_mul,hs,mul_assoc,mul_div_cancel₀ _ (show (m : ℝ)^2 ≠ 0 by positivity)] at ht
  apply ht.congr'
  filter_upwards with n
  change _ = ((A n).ncard : ℝ) / _
  rw [length,Nat.cast_sum,Finset.sum_div]

end ModDensity
end SquarefulTriples
