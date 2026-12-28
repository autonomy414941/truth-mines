module

public import TruthMines.Results.UniformSquarefree.Coordinates
public import TruthMines.Results.UniformSquarefree.Parameters
public import TruthMines.Results.UniformSquarefree.Envelope
public import TruthMines.Results.SquarefreeBoxes.Samples

/-!
# Dominating a sequence of polynomials by one family

Divisibility transfers for a fixed power of the auxiliary polynomial.
Squarefreeness in the individual rational polynomial rings then removes
the power, without a separability hypothesis in the ultraproduct.
-/

@[expose] public section

open Filter Polynomial SquarefreeBoxes
noncomputable section
namespace UniformSquarefree

abbrev rat (f : ℤ[X]) := f.map (Int.castRingHom ℚ)

variable {κ τ : Type} {u : Ultrafilter κ}

lemma descend {p : Poly τ} {t : κ → τ → ℕ} {k d : ℕ} {f : κ → ℤ[X]}
    (hd : ∀ i, (f i).natDegree ≤ d) (hs : ∀ i, Squarefree (rat (f i)))
    (h : (sequence d f).map (up u) ∣ atBase p (coord u t) ^ k) :
    ∀ᶠ i in u, rat (f i) ∣ rat (fibre p (t i)) := by
  let a := fun j i => point (t i) j
  let q := atBase p a
  have he : (q ^ k).map (up u) = atBase p (coord u t) ^ k := by
    rw [Polynomial.map_pow,map_atBase]
    rfl
  rw [← he] at h
  filter_upwards [transfer_dvd h] with i hi
  rw [at_sequence i (hd i),Polynomial.map_pow,map_atBase] at hi
  unfold rat fibre
  rw [map_atBase]
  have hae : atIndex i ∘ a = Int.castRingHom ℚ ∘ (fun j => (t i j : ℤ)) := by
    funext j
    simp [a,atIndex,point]
  rw [hae] at hi
  exact (hs i).isRadical k _ hi

theorem dominate (u : Ultrafilter κ) (d : ℕ) (f : κ → ℤ[X])
    (hd : ∀ i, (f i).natDegree ≤ d) (hs : ∀ i, Squarefree (rat (f i))) :
    ∃ (τ : Type) (_ : Fintype τ) (j : τ → Slots d) (p : Poly τ),
      let t := fun i => data (f i) ∘ j
      AlgebraicIndependent ℚ (coord u t) ∧ Certificate p ∧
        ∀ᶠ i in u, rat (f i) ∣ rat (fibre p (t i)) := by
  let z := coord u (fun i => data (d := d) (f i))
  let E := Algebra.adjoin ℤ (Set.range z)
  obtain ⟨F,hF⟩ := lives_over u d f
  have hn : F ≠ 0 := by
    intro he
    rw [he,Polynomial.map_zero] at hF
    obtain ⟨i,hi⟩ := (transfer_zero hF.symm).exists
    rw [at_sequence i (hd i)] at hi
    exact (hs i).ne_zero hi
  obtain ⟨τ,ft,w,j,hb,ha,hw⟩ := parameters z
  obtain ⟨p,k,hc,h⟩ := envelope hb hn
  refine ⟨τ,ft,j,p,ha,hc,descend (k := k) hd hs ?_⟩
  have he := Polynomial.map_dvd E.val.toRingHom h
  change F.map E.val.toRingHom ∣ (atBase p w ^ k).map E.val.toRingHom at he
  rw [hF,Polynomial.map_pow,map_atBase] at he
  change _ ∣ atBase p (E.val ∘ w) ^ k at he
  rw [hw] at he
  exact he

end UniformSquarefree
