-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Rates

/-!
# Polynomial degree and polynomially many exceptional rows

For fixed coding depth, the step from arbitrary shallow reference tests to
a common budget is uniform in all their truth tables. The accuracy parameter
is chosen from bounds on the dimensions alone.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Rates
open Filter Switch
noncomputable section

variable {T R k N h q W M d L : Seq}

lemma poly_price (hk : Poly k) : Poly (fun n ↦ price (k n)) := by
  simp only [price_formula]
  have hs := hk.add (.const 1)
  exact (Poly.const 2).mul ((hs.mul (hs.mul (.const 2))).pow 2)

lemma poly_width (J : ℕ) (ht : Poly T) (hk : Poly k) :
    Poly (fun n ↦ width J (T n) (k n)) :=
  ((ht.add (.const 1)).pow _).mul hk

lemma poly_cutoff (J : ℕ) (ht : Poly T) (hk : Poly k) :
    Poly (fun n ↦ cutoff J (T n) (k n)) := by
  have hw := poly_width J ht hk
  have hb := ((Poly.const 2).mul (poly_price hw)).add (.const 1)
  exact (hb.pow (2*J+1)).mul (hw.mul hw)

lemma poly_noise (hd : Poly d) (hl : Poly L) :
    Poly (fun n ↦ noise (d n) (L n)) :=
  ((Poly.const 6).mul ((hd.mul hl).pow 3)).add (.const 1)

lemma poly_limit (hd : Poly d) (ht : Poly T) (hr : Poly R) (hl : Poly L) :
    Poly (fun n ↦ limit (d n) (T n) (R n) (L n)) :=
  (ht.mul hl).add (hr.mul (poly_noise hd hl))

lemma poly_layers (hd : Poly d) (ht : Poly T) (hr : Poly R) (J : ℕ) :
    Poly (fun n ↦ layers (d n) (T n) (R n) J) := by
  induction J with
  | zero => exact .const 1
  | succ J ih =>
    simp only [layers]
    exact (ih.add (ht.mul (poly_limit hd ht hr ih))).add (hr.mul (poly_noise hd ih))

lemma poly_exceptions (J : ℕ) (ht : Poly T) (hr : Poly R) (hk : Poly k) :
    Poly (fun n ↦ exceptions J (T n) (R n) (k n)) := by
  have hd := poly_cutoff J ht hk
  exact poly_limit hd ht hr (poly_layers hd ht hr J)

lemma small_amp (hn : ∀ᶠ n in atTop, n ≤ k n) (hm : Small k M)
    (hr : Poly R) (j : ℕ) : Small k (fun n ↦ amp (M n) (R n) j) := by
  induction j with
  | zero => exact (Poly.const 0).small hn
  | succ j ih =>
    simp only [amp]
    have hb := (((Poly.const 2).mul hr).add (.const 1)).small hn
    exact hb.mul (ih.add hn hm)

lemma small_expense (J : ℕ) (ht : Poly T) (hr : Poly R) (hk : Poly k)
    (hn : ∀ᶠ n in atTop, n ≤ k n)
    (hN : Small k N) (hh : Small k h) (hq : Small k q) (hW : Small k W) :
    Small k (fun n ↦ expense J (T n) (R n) (k n) (N n) (h n) (q n) (W n)) := by
  have ht2 := (Poly.const 2).small hn
  have hz := (Poly.const 1).small hn
  have ha := (hN.add hn (hh.mul ht2)).mul hW
  have hm := (ha.add hn ha).add hn hq
  have hA := small_amp hn hm (poly_price (poly_width J ht hk)) (2*J+1)
  have hd := poly_cutoff J ht hk
  have hl := poly_layers hd ht hr J
  have hb := (((hd.mul hl).add (.const 1)).small hn).add hn (ht2.mul hN)
  have hc := (((Poly.const (J+1)).small hn).mul (hq.add hn hh)).mul hb
  exact hA.mul ((hc.add hn hz).pow 2)

/-- In particular the choice of k need not depend on the actual probes or
on any prefix of a partially fixed oracle. -/
theorem growth (J : ℕ) (ht : Poly T) (hr : Poly R) (hl : Poly L)
    (hN : Exp N) (hh : Exp h) (hq : Exp q) (hW : Exp W) :
    ∃ k : Seq, Poly k ∧ Poly (fun n ↦ exceptions J (T n) (R n) (k n)) ∧
      ∀ᶠ n in atTop, 0 < k n ∧ L n ≤ k n ∧
        expense J (T n) (R n) (k n) (N n) (h n) (q n) (W n) ≤ 2^k n := by
  obtain ⟨a,ha,ha'⟩ := hN
  obtain ⟨b,hb,hb'⟩ := hh
  obtain ⟨c,hc,hc'⟩ := hq
  obtain ⟨z,hz,hz'⟩ := hW
  let k (n : ℕ) := n*(1 + L n + a n + b n + c n + z n)
  have hp : Poly k := Poly.id.mul (((((Poly.const 1).add hl).add ha).add hb).add hc |>.add hz)
  have hn : ∀ᶠ n in atTop, n ≤ k n :=
    Eventually.of_forall fun n ↦ Nat.le_mul_of_pos_right n (by omega)
  have ea : Small k N := small_of_log a ha'
    (Eventually.of_forall fun n ↦ Nat.mul_le_mul_left _ (by omega))
  have eb : Small k h := small_of_log b hb'
    (Eventually.of_forall fun n ↦ Nat.mul_le_mul_left _ (by omega))
  have ec : Small k q := small_of_log c hc'
    (Eventually.of_forall fun n ↦ Nat.mul_le_mul_left _ (by omega))
  have ez : Small k W := small_of_log z hz'
    (Eventually.of_forall fun n ↦ Nat.mul_le_mul_left _ (by omega))
  have he := (small_expense J ht hr hp hn ea eb ec ez).bound
  refine ⟨k,hp,poly_exceptions J ht hr hp,?_⟩
  filter_upwards [eventually_gt_atTop 0,hn,he] with n hn' h1 h2
  refine ⟨hn'.trans_le h1,?_,h2⟩
  exact le_trans (by omega : L n ≤ 1 + L n + a n + b n + c n + z n)
    (Nat.le_mul_of_pos_left _ hn')

lemma Poly.half (hf : Poly N) : ∀ᶠ n in atTop, N n < 2^(n/2) := by
  filter_upwards [(hf.pow 3).bound, eventually_ge_atTop 2] with n hn hn'
  by_contra! h
  have hx := Nat.pow_le_pow_left h 3
  rw [← pow_mul] at hx
  exact not_le_of_gt hn ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : n ≤ n/2*3)).trans hx)

end
end TruthMines.Results.BooleanOracle.Rates
