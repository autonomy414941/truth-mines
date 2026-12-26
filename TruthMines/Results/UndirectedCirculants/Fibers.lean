module

public import TruthMines.Results.UndirectedCirculants.Directions


/-! # Lifting signed representations in a cyclic extension -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {I J : Type} {h w M t W : ℕ}

def Hit (h : ℕ) (a : I → ZMod w) (x : ZMod w) : Prop :=
  ∃ (e : Fin h ↪ I) (s : Fin h → Fin 2), ∑ i, (sign (s i) : ZMod w) * a (e i) = x

theorem Hit.extend {a : I → ZMod w} {b : J → ZMod w} {x : ZMod w}
    (hx : Hit h a x) (f : I ↪ J) (hf : ∀ i, b (f i) = a i) : Hit h b x := by
  obtain ⟨e, s, he⟩ := hx
  exact ⟨e.trans f, s, by simpa only [Function.Embedding.trans_apply, hf] using he⟩

theorem reindex [Fintype I] (a : I → ZMod w) (ha : Restricted h 2 w a) :
    ∃ b : Fin (Fintype.card I) → ZMod w, Restricted h 2 w b := by
  let e := Fintype.equivFin I
  exact ⟨a ∘ e.symm, fun x => Hit.extend (ha x) e.toEmbedding (fun i => e.symm_apply_apply i |>
    congrArg a)⟩

def project (w M : ℕ) : ZMod (w*M) →+* ZMod w := ZMod.castHom (dvd_mul_right w M) _

/-- All multiples of w can be reached by adding the image of the high digit.
This holds even when w and M share prime factors. -/
theorem high_map (w M : ℕ) :
    ∃ φ : ZMod M →+ ZMod (w*M), ∀ z, project w M z = 0 → ∃ y, φ y = z := by
  let f := w • Int.castAddHom (ZMod (w*M))
  have hf : f (M : ℤ) = 0 := by
    change w • ((M : ℤ) : ZMod (w*M)) = 0
    rw [nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
  refine ⟨ZMod.lift M ⟨f, hf⟩, ?_⟩
  intro z hz
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast] at hz
  obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨v, ?_⟩
  rw [ZMod.lift_coe]
  change w • (v : ZMod (w*M)) = _
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

theorem main_fibers [NeZero w] (a : Fin t → ZMod w) (hs : Spread h t M W) :
    ∃ b : Fin t × Fin W → ZMod (w*M),
      ∀ c, project w M c = 0 → ∀ x, Hit h a (project w M x) → Hit h (fun i => c + b i) x := by
  obtain ⟨φ, hφ⟩ := high_map w M
  obtain ⟨v, hv⟩ := hs
  let g (j : Fin t) : ZMod (w*M) := (a j).val
  refine ⟨fun p => g p.1 + φ (v p.1 p.2), ?_⟩
  rintro c hc x ⟨e, s, he⟩
  let z := ∑ i, (sign (s i) : ZMod (w*M)) * (c + g (e i))
  have hz : project w M (x - z) = 0 := by
    simp [z, g, hc, he]
  obtain ⟨y, hy⟩ := hφ _ hz
  obtain ⟨u, hu⟩ := hv e s y
  let f : Fin h ↪ Fin t × Fin W :=
    ⟨fun i => (e i, u i), fun _ _ he => e.injective (congrArg Prod.fst he)⟩
  refine ⟨f, s, ?_⟩
  change (∑ i, (sign (s i) : ZMod (w*M)) * (c + (g (e i) + φ (v (e i) (u i))))) = x
  simp_rw [← add_assoc, mul_add (sign _ : ZMod (w*M)) (_ + _) (φ _)]
  rw [sum_add_distrib]
  simp only [← zsmul_eq_mul, ← map_zsmul, ← map_sum]
  simp only [zsmul_eq_mul, hu, hy, z, add_sub_cancel]

end TruthMines.Results.UndirectedCirculants
