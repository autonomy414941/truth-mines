# Myers–Perry smooth exterior rigidity (work in progress)

The exact proposed claim is `Claim.smoothRigidity` in Statement.lean.
It concerns effective circle symmetry for sufficiently close smooth
stationary vacuum perturbations of each fixed rotating subextremal
five-dimensional Myers–Perry exterior, with a prescribed stationary
identification. No completed proof or Ready submission is claimed.

- [HANDOFF.md](HANDOFF.md): verified API, exact remaining internal
  targets, dependencies and scope.
- [Proof.md](Proof.md): reference geometry, uniform radial sign,
  periodic germ and global continuation blueprint.
- [Analysis.md](Analysis.md): exterior-only null germ and full-shell
  wave–transport/Carleman blueprint.
- `checks/reference.py`: exact free-chart polynomial identity audit;
  this is not an in-kernel witness of the complete reference model.

The merged dimension-five wave–transport equations are used directly.
The nondegenerate geometry, integrated estimates and global action must
still be proved before creating Solution.lean or seeking an upstream PR.
