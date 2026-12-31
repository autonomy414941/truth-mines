module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormDirections
public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormIntervals

/-!
# Lattice points near real roots in a prescribed residue class

Only use the strip estimate while the transverse scale U³/H² is at
least the modulus. Outside this range the global height estimates
take over.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {m n : ℕ} {U H W : ℝ} {F : ℤ[X]}

private lemma strip_count (hm : 0 < m) (r : Point) (t : Direction)
    (hh : (m : ℝ) ≤ H) (hw : (m : ℝ) ≤ W) :
    Bound (fun p => congr m p r ∧ ht p ≤ 2*H ∧ |transverse t (realPt p)| ≤ W)
      (32*H*W/(m : ℝ)^2) := by
  have hh' : (m : ℝ) ≤ 2*H := by linarith [Nat.cast_nonneg (α := ℝ) m]
  cases t with
  | none =>
    refine ((central hm r.1 hh').product (central hm r.2 hw)).weaken
      (le_of_eq (by ring)) |>.mono ?_
    rintro p ⟨⟨h₁,h₂⟩,hp,h⟩
    exact ⟨⟨h₁,(max_le_iff.mp hp).1⟩,h₂,h⟩
  | some t =>
    have hb (b : ℤ) := (band hm r.1 (t*(b : ℝ)) hw).map (fun a => (a,b))
    have hw' := (Nat.cast_nonneg _).trans hw
    have hc := (central hm r.2 hh').index (show 0 ≤ 4*W/m by positivity) (fun b _ => hb b)
    refine hc.weaken (le_of_eq (by ring)) |>.mono ?_
    rintro p ⟨⟨h₁,h₂⟩,hp,h⟩
    exact ⟨p.2,⟨h₂,(max_le_iff.mp hp).2⟩,p.1,⟨h₁,h⟩,rfl⟩

private lemma narrow {K : ℝ} {p : Point} {r : Direction} (hk : 0 < K) (hn : 3 ≤ n)
    (hu : 0 < U) (hh : U ≤ H) (hp : H ≤ ht p) (hb : |(form F n p : ℝ)| ≤ 4*U^n)
    (he : |transverse r ((ht p)⁻¹ • realPt p)| ≤ K * |poly F n ((ht p)⁻¹ • realPt p)|) :
    |transverse r (realPt p)| ≤ 4*K*U^3/H^2 := by
  have hh' := hu.trans_le hh
  have hp' := hh'.trans_le hp
  rw [transverse_scale,abs_mul,abs_inv,abs_of_pos hp',poly_scale,poly_real,abs_mul,
    abs_pow,abs_inv,abs_of_pos hp',inv_pow,inv_mul_le_iff₀ hp'] at he
  have ht : U^n * H^2 * ht p ≤ U^3 * ht p^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    calc
      _ = U^3 * (U^j * H^2 * ht p) := by ring
      _ ≤ U^3 * (ht p^j * ht p^2 * ht p) := by gcongr; exact hh.trans hp
      _ = _ := by ring
  apply he.trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) hk.le) hp'.le)
  field_simp
  linarith

theorem sublevel_tail (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Point) (U L : ℝ), 0 < m → 1 ≤ U → U ≤ L →
      Bound (fun p => (congr m p r ∧ |(form F n p : ℝ)| ≤ 4*U^n ∧ (m : ℝ) * ht p^2 ≤ U^3)
        ∧ L ≤ ht p) (C * U^3 / (m : ℝ)^2 / L) := by
  obtain ⟨S,K,hK,h⟩ := directions hf hn hu (by omega)
  let A := (#S+1 : ℝ)*32*(4*(K+1))
  have ha : 0 < A := by unfold A; positivity
  have hg := geometric_pos (show (-1:ℝ) < 0 by norm_num)
  refine ⟨geometric (-1)*A,by positivity,?_⟩
  intro m r U L hm hU hL
  have hp := zero_lt_one.trans_le hU
  have hl := hp.trans_le hL
  rw [show geometric (-1)*A*U^3/(m : ℝ)^2/L =
    geometric (-1)*(A*U^3/(m : ℝ)^2)*L^(-1:ℝ) by rw [rpow_neg_one]; ring]
  apply Bound.dyadic ht (by norm_num) (by positivity) (hU.trans hL)
  intro H hH
  have h₀ := hL.trans hH
  have hh := hp.trans_le h₀
  by_cases hsize : (m : ℝ) * H^2 ≤ U^3
  · have hm' : (m : ℝ) ≤ H := by
      apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
      exact hsize.trans ((pow_le_pow_left₀ hp.le h₀ 3).trans_eq (by ring))
    let W := 4*(K+1)*U^3/H^2
    have hw : (m : ℝ) ≤ W := by
      unfold W
      rw [le_div_iff₀ (by positivity)]
      exact hsize.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have hs := Bound.uniform (t := S) (fun t _ => strip_count hm r t hm' hw)
    refine (hs.weaken ?_).mono ?_
    · apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (b := 1) zero_le_one)
        (by unfold W; positivity : 0 ≤ 32*H*W/(m : ℝ)^2)).trans_eq
      rw [rpow_neg_one]
      unfold A W
      field_simp
    rintro p ⟨⟨hc,hb,_⟩,h₁,h₂⟩
    obtain ⟨t,ht',he⟩ := h _ (unit_pt (hh.trans_le h₁))
    refine ⟨t,ht',hc,h₂,(narrow hK (by omega) hp h₀ h₁ hb he).trans ?_⟩
    unfold W
    gcongr
    linarith
  intro s hs
  have h₀ : s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p h₁
    obtain ⟨⟨_,_,hb⟩,ht',_⟩ := hs p h₁
    exact hsize ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le ht' _) (Nat.cast_nonneg _)).trans hb)
  rw [h₀,card_empty,Nat.cast_zero]
  positivity

theorem sublevel (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Point) (U : ℝ), 0 < m → (m : ℝ) ≤ U →
      Bound (fun p => congr m p r ∧ |(form F n p : ℝ)| ≤ 4*U^n ∧ (m : ℝ) * ht p^2 ≤ U^3)
        (C * U^2 / (m : ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := sublevel_tail hf hn hu h6
  refine ⟨16+C,by positivity,?_⟩
  intro m r U hm hU
  have ho : 1 ≤ U := (show (1:ℝ) ≤ m by exact_mod_cast hm).trans hU
  have hp := zero_lt_one.trans_le ho
  refine (((square_residue hm r hU).or (h m r U U hm ho le_rfl)).weaken ?_).mono ?_
  · exact le_of_eq (by field_simp)
  intro p h'
  rcases le_total (ht p) U with h₁ | h₁
  · exact Or.inl ⟨h'.1,h₁⟩
  exact Or.inr ⟨h',h₁⟩

end RationalTwists
