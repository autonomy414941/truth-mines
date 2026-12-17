# Rare resonances in full-spectrum localization of the random XXZ chain

Status: open

For the iid uniform random-field spin-1/2 XXZ chain at Δ=1, can a complete diagonalization by localized binary integrals of motion hold? Quantify the necessary fluctuations of any such diagonalization at strong but finite disorder. See [physics problem 008](https://github.com/jgmcm/problems/blob/main/catalogue/problems/008_full_spectrum_mbl_xxz.txt).

* Prior art (source checks). [Imbrie](https://arxiv.org/abs/1403.7837) uses a level-attraction hypothesis in a related chain. [Elgart–Klein](https://arxiv.org/abs/2502.01831) treat a low-energy window. [Macera](https://arxiv.org/abs/2307.07626) studies the averaged one-particle correlator and [Alfaro Miranda et al.](https://doi.org/10.1103/PhysRevB.110.214210) study rare XXZ correlations numerically. The Anderson result in OpenAI Math 261 concerns other dimensions and localization of spectrum.
* Strategy (argument to test). Adapt the Gram comparison and two-sided local transfer of [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/) to the one-spin-flip sector. Use Schur elimination of two barriers and the intervening segment to tune a pair of wells. Test all spectral masks simultaneously, including joint labels chosen by an arbitrary diagonalizing unitary. Try to prove a probability cost with base proportional to log(W)/W by taking disjoint geometric ranges for each intervening field. This should distinguish a uniform obstruction from the broader question allowing exceptional sites.
