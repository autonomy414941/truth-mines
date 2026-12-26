module

public import TruthMines.Results.EFunctions.Optimal

/-!
# Choosing a stable module of minimal rank

Use the largest weight of a nonsingular test determinant on each
polynomial frame. This choice is independent of the auxiliary polynomial
and all scale parameters.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset

variable {I L : Type} {g : Poly} {D : Connection g (I → Poly)}
    {f : L → Test I} {w : L → ℕ} {B d : ℕ}

def Cheap (D : Connection g (I → Poly)) (f : L → Test I) (w : L → ℕ) (B d : ℕ) : Prop :=
  0 < d ∧ ∃ (b : Fin d → I → Poly) (C : Matrix (Fin d) (Fin d) Poly),
    LinearIndependent Poly b ∧ Stable D b C ∧
    ∀ u, testDet f b u ≠ 0 → ∑ i, w (u i) < B*d

structure Minimal (D : Connection g (Fin d → Poly)) (f : L → Test (Fin d)) (w : L → ℕ)
    (u : Fin d → L) (B : ℕ) : Prop where
  optimal : Optimal f w u
  cheap : ∑ i, w (u i) < B*d
  proper : ∀ r < d, ¬ Cheap D f w B r

private lemma cheap_full [Fintype L] [Fintype I] (D : Connection g (I → Poly))
    (f : L → Test I) (h : ∑ l, w l < B * Fintype.card I) :
    Cheap D f w B (Fintype.card I) := by
  let b := Module.finBasisOfFinrankEq Poly (I → Poly) (Module.finrank_pi Poly (ι := I))
  let C := Matrix.of fun i j => b.repr (D.op (b i)) j
  have hd : 0 < Fintype.card I := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  exact ⟨hd,b,C,b.linearIndependent,fun i => (b.sum_repr _).symm,
    fun u hu => (weight_le _ hu).trans_lt h⟩

lemma testDet_restrict {J : Type} [Fintype J] [DecidableEq J] (f : L → Test I)
    (b : J → I → Poly) (u : J → L) :
    testDet (restrictTests f b) unitFrame u = testDet f b u := by
  have he (j : J) : combine b (unitFrame j) = b j := by
    simp [combine_apply, unitFrame, Pi.single_apply, ite_smul]
  simp [testDet, testMat, restrictTests, he]

lemma Cheap.lift {b : Fin d → I → Poly} {C : Matrix (Fin d) (Fin d) Poly} {r : ℕ}
    (h : Cheap (Connection.coordinates g Cᵀ) (restrictTests f b) w B r)
    (hb : LinearIndependent Poly b) (hs : Stable D b C) : Cheap D f w B r := by
  obtain ⟨hr,v,T,hv,ht,h₁⟩ := h
  refine ⟨hr,combine b ∘ v,T,hv.map' _ (LinearMap.ker_eq_bot.mpr (combine_injective hb)),?_,h₁⟩
  intro i
  simp only [Function.comp_apply, hs.combine_op, ht i, mix, map_sum, map_smul]

theorem minimal_exists [Fintype L] [Fintype I] (D : Connection g (I → Poly))
    (hc : ∀ i, ∃ l, f l = coord i) (h : ∑ l, w l < B * Fintype.card I) :
    ∃ (d : ℕ) (b : Fin d → I → Poly) (C : Matrix (Fin d) (Fin d) Poly) (u : Fin d → L),
      0 < d ∧ LinearIndependent Poly b ∧ Stable D b C ∧
        Minimal (Connection.coordinates g Cᵀ) (restrictTests f b) w u B := by
  classical
  have hex : ∃ d, Cheap D f w B d := ⟨_,cheap_full D f h⟩
  let d := Nat.find hex
  obtain ⟨hd,b,C,hb,hC,hbnd⟩ : Cheap D f w B d := Nat.find_spec hex
  obtain ⟨m,hm⟩ := exists_minor hb
  choose v hv using hc
  have h₀ : testDet (restrictTests f b) unitFrame (v ∘ m) ≠ 0 := by
    rw [testDet_restrict]
    have he : testDet f b (v ∘ m) = testDet coord b m := by
      simp only [testDet, testMat, Function.comp_apply, hv]
    rw [he, testDet_coord]
    exact mt Polynomial.coe_eq_zero_iff.mp hm
  obtain ⟨u,hu⟩ := exists_optimal w ⟨_,h₀⟩
  refine ⟨d,b,C,u,hd,hb,hC,hu,hbnd u (by rw [← testDet_restrict]; exact hu.ne),?_⟩
  exact fun r hr he => Nat.find_min hex hr (he.lift hb hC)

lemma Minimal.high {A : Matrix (Fin d) (Fin d) Poly} {f : L → Test (Fin d)} {u : Fin d → L}
    (h : Minimal (Connection.coordinates g A) f w u B) {N R : ℕ} (hn : N < R*B) :
    High (Connection.coordinates g A) f w R N := by
  classical
  intro r b C hr hrd hb hs
  by_contra! hh
  apply h.proper r hrd
  refine ⟨hr,b,C,hb,hs,fun v hv => ?_⟩
  by_contra! he
  have hi := Nat.mul_lt_mul_of_pos_left hn hr
  rw [show r*(R*B) = R*(B*r) from by ring] at hi
  exact hi.not_ge ((Nat.mul_le_mul_left R he).trans (hh v hv))

/-- The gap between the degree and the target order can pay any fixed
cost per differentiation. -/
theorem budget {c : ℕ} (h : c < B*d) (M : ℕ) :
    ∃ R N K : ℕ, 0 < R ∧ R*c < d*N ∧ d*N < R*c+K ∧ N + M*(K+1) < R*B := by
  let K := d+1
  let T := M*(K+1)+2
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)
  have he : d*(c*T+1) = d*T*c+d := by ring
  refine ⟨d*T,c*T+1,K,by unfold T; positivity,by omega,by unfold K; omega,?_⟩
  calc
    _ < (c+1)*T := by rw [add_mul, one_mul]; unfold T; omega
    _ ≤ B*d*T := Nat.mul_le_mul_right T h
    _ = _ := by ring

end TruthMines.EFunctions
