module

public import TruthMines.Results.TwistDivisors.Selberg.Inverse
public import TruthMines.Results.TwistDivisors.Arch.Gamma

/-! # Converting the complex gamma factors to the ordinary Selberg normalization -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch

/-- The real rescaling k cancels from the reflection identity. -/
structure Normalization (M : ℂ → ℂ) where
  Q : ℝ
  P : List Parameter
  k : ℝ
  positive : 0 < Q
  nonzero : 0 < k
  cancels : ∀ s : ℂ, 0 < s.re → M s * inverse Q P s = k

namespace Normalization

variable {M N : ℂ → ℂ}

def one : Normalization (fun _ => 1) :=
  ⟨1,[],1,one_pos,one_pos,fun _ _ => by simp [inverse]⟩

def mul (X : Normalization M) (Y : Normalization N) : Normalization (fun s => M s * N s) where
  Q := X.Q * Y.Q
  P := X.P ++ Y.P
  k := X.k * Y.k
  positive := mul_pos X.positive Y.positive
  nonzero := mul_pos X.nonzero Y.nonzero
  cancels s hs := by
    rw [inverse_mul X.positive Y.positive, mul_mul_mul_comm,X.cancels _ hs,Y.cancels _ hs,ofReal_mul]

def single (i : Twist) (L j : ℕ) :
    Normalization (fun s => (i.q : ℂ)^s * Gammaℂ (s + (shift L j : ℂ))) where
  Q := (i.q:ℝ)/(2*Real.pi)
  P := [⟨1,shift L j,one_pos,by rw [ofReal_re];exact shift_nonneg L j⟩]
  k := 2 * (2*Real.pi) ^ (-(shift L j))
  positive := div_pos (q_pos i) (by positivity)
  nonzero := by positivity
  cancels s hs := by
    have hq := q_pos i
    have hπ : 0 < 2*Real.pi := by positivity
    have hn := ofReal_ne_zero.mpr hπ.ne'
    have hp : ((↑(2 * Real.pi) : ℂ) ^ s) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
    have hq' : (i.q:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast i.pos.ne'))
    have hg := Gamma_ne_zero_of_re_pos (by rw [add_re,ofReal_re]; exact add_pos_of_pos_of_nonneg hs (shift_nonneg L j) : 0 < (s + (shift L j:ℂ)).re)
    simp only [inverse,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ofReal_one,one_mul]
    rw [ofReal_div,div_cpow_ofReal_nonneg hq.le hπ.le,ofReal_natCast, Gammaℂ_def,
      show (2 * (Real.pi:ℂ)) = (↑(2*Real.pi) : ℂ) by push_cast; rfl,neg_add,
      cpow_add _ _ hn, ofReal_mul 2 ((2*Real.pi)^(-shift L j)), ofReal_ofNat,
      ofReal_cpow hπ.le,ofReal_neg]
    simp only [cpow_neg]
    field_simp

def many (i : Twist) (L n : ℕ) : Normalization (G n L i) := by
  induction n with
  | zero =>
    rw [show G 0 L i = fun _ => 1 by ext1 s;simp [G,conductor,factors]]
    exact one
  | succ n ih =>
    have he : G (n+1) L i = fun s => G n L i s * ((i.q:ℂ)^s * Gammaℂ (s + (shift L n : ℂ))) := by
      ext1 s
      simp only [G,Pi.mul_apply,conductor,factors,Finset.prod_range_succ,
        cpow_nat_mul,pow_succ]
      ring
    rw [he]
    exact ih.mul (single i L n)

def combined (i : Twist) (L : ℕ) : Normalization (arch L i) := by
  rw [show arch L i = fun s => G 8 L i s * G 12 (L+8) i s from
    funext (fun s => (G_product L i s).symm)]
  exact (many i L 8).mul (many i (L+8) 12)

end Normalization

end TruthMines.Results.TwistDivisors.Selberg
