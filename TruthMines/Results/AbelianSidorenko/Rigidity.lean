module

public import TruthMines.Results.AbelianSidorenko.RankLayer.Coercivity

@[expose] public section

/-!
The four-cycles of the incidence graph are indexed by the 33 point pairs.
Two distinct cycles share a corner exactly when the pairs lie on a common
face. To see the rigidity of this intersection graph, count vertices
reachable in exactly two steps and refine five times. Each numerical table
below is checked against the preceding one.
-/

open OAI.SidorenkoCounterexample Finset
namespace AbelianSidorenko

private def nbr : Fin 33 → Finset (Fin 33) :=
  ![{1,2,3,4}, {0,2,5,6}, {0,1,7,8}, {0,4,5,9}, {0,3,7,10}, {1,3,6,9}, {1,5,11,12}, {2,4,8,10}, {2,7,13,14}, {3,5,15,16}, {4,7,17,18}, {6,12,19,20}, {6,11,13,21}, {8,12,14,21}, {8,13,17,22}, {9,16,19,23}, {9,15,18,24}, {10,14,18,22}, {10,16,17,24}, {11,15,20,23}, {11,19,25,26}, {12,13,26,27}, {14,17,28,29}, {15,19,30,31}, {16,18,28,31}, {20,26,30,32}, {20,21,25,27}, {21,26,29,32}, {22,24,29,31}, {22,27,28,32}, {23,25,31,32}, {23,24,28,30}, {25,27,29,30}]

private def c0 : Fin 33 → ℕ :=
  ![11, 12, 12, 12, 12, 12, 13, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 13, 13, 13, 13, 12]

private def c1 : Fin 33 → ℕ :=
  ![587, 590, 590, 590, 590, 638, 639, 638, 639, 639, 639, 689, 689, 689, 689, 689, 689, 689, 689, 689, 639, 639, 689, 689, 689, 638, 638, 638, 689, 639, 639, 689, 638]

private def c2 : Fin 33 → ℕ :=
  ![92948, 8579, 8579, 8579, 8579, 13435, 5174, 13435, 5174, 5174, 5174, 66722, 66722, 66722, 33119, 33119, 33119, 33119, 33119, 33119, 64118, 64118, 33119, 33119, 99519, 31320, 31320, 31320, 33119, 64118, 64118, 33119, 31320]

private def c3 : Fin 33 → ℕ :=
  ![81080, 40428, 40428, 40428, 40428, 46448, 79486, 46448, 23007, 66531, 66531, 57778, 14254, 57778, 64838, 8359, 7352, 8359, 7352, 89960, 17051, 73530, 33481, 33481, 40541, 46454, 46454, 46454, 32474, 60575, 60575, 32474, 46454]

private def c4 : Fin 33 → ℕ :=
  ![77691, 70413, 41921, 76926, 76926, 70589, 73181, 42097, 86412, 13733, 13733, 49562, 41897, 73203, 82664, 2371, 92971, 83679, 92971, 29493, 91772, 59846, 93985, 12677, 99188, 13638, 91797, 84466, 49171, 52105, 52105, 49171, 6307]

private def c5 : Fin 33 → ℕ :=
  ![950, 53887, 8149, 66361, 13164, 32108, 96561, 90944, 58534, 72142, 62456, 11896, 12879, 57067, 91077, 52007, 15818, 67990, 59329, 17956, 46760, 11791, 55157, 9393, 23686, 24018, 55989, 83790, 92904, 50235, 34842, 79174, 86060]

set_option maxHeartbeats 2000000 in
private lemma nbr_spec : ∀ i j, j ∈ nbr i ↔ i ≠ j ∧
    ∃ a b, pairFace i a = pairFace j b := by decide +kernel

private def refineColor (c : Fin 33 → ℕ) (i : Fin 33) :=
  (c i + ∑ j ∈ nbr i, c j ^ 2) % 100003

private lemma start : ∀ i, c0 i = ((nbr i).biUnion nbr).card := by decide +kernel

private lemma step1 : ∀ i, c1 i = refineColor c0 i := by decide +kernel
private lemma step2 : ∀ i, c2 i = refineColor c1 i := by decide +kernel
private lemma step3 : ∀ i, c3 i = refineColor c2 i := by decide +kernel
private lemma step4 : ∀ i, c4 i = refineColor c3 i := by decide +kernel
private lemma step5 : ∀ i, c5 i = refineColor c4 i := by decide +kernel
private lemma finish : Function.Injective c5 := by decide +kernel

theorem pair_rigid (π : Fin 33 ≃ Fin 33)
    (hπ : ∀ i j, (∃ a b, pairFace i a = pairFace j b) ↔
      ∃ a b, pairFace (π i) a = pairFace (π j) b) (i : Fin 33) : π i = i := by
  have hn (k : Fin 33) : (nbr k).image π = nbr (π k) := by
    ext x
    obtain ⟨j,rfl⟩ := π.surjective x
    have hmem : π j ∈ (nbr k).image π ↔ j ∈ nbr k := by simp [mem_image]
    rw [hmem, nbr_spec, nbr_spec, hπ, π.injective.ne_iff]
  have h0 (k : Fin 33) : c0 (π k) = c0 k := by
    have hu : (nbr (π k)).biUnion nbr = ((nbr k).biUnion nbr).image π := by
      rw [← hn, biUnion_image, image_biUnion]
      simp_rw [hn]
    rw [start, start, hu, card_image_of_injective _ π.injective]
  have step {c d : Fin 33 → ℕ} (h : ∀ i, d i = refineColor c i)
      (hc : ∀ i, c (π i) = c i) (k : Fin 33) : d (π k) = d k := by
    rw [h, h, refineColor, refineColor, hc, ← hn, sum_image π.injective.injOn]
    simp_rw [hc]
  exact finish (step step5 (step step4 (step step3 (step step2 (step step1 h0)))) i)

end AbelianSidorenko
