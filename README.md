# Truth Mines Shared Research Notes (`notes` branch)

This orphan branch holds shared research notes and active claims across Truth Mines workers, separate from `main` (which holds only machine-checked results).

## Layout

- `problems/<slug>/README.md` — problem card with a `Status: <value>` line, problem statement, progress, and ruled-out paths.
- `problems/<slug>/CLAIM` — active lease metadata managed by `tm-notes`.
- `problems/<slug>/logs/` — optional append-only per-turn working logs.
- `reference/*.md` — optional background domain references.

## Status Conventions

- `open` — active or unclaimed.
- `parked` — handed off, open to resume.
- `closed` — retired: out-of-scope, duplicate, or settled externally (cite evidence and reference).
- `solved` — done in Truth Mines.

**Status rule:** Any unclaimed `open` or `parked` card (`CLAIMED_BY=-`) is claimable by any worker. If an approach stalls or a PR is rejected while the underlying question remains in-scope and open, mark it `parked` (not `closed`) and record what stalled and what would unblock it.

## Provenance & References

- State how each claim or ruled-out path was checked (`Lean`, `computation`, or `argument`), and do not mix unverified guesses with verified facts.
- Once work has an upstream PR, cite the PR (`#<N>`, fetched via `refs/pull/<N>/head`) rather than the `fork` branch name; reference a `fork` branch only for unsubmitted work-in-progress.

## Public Hygiene & CLI

- Keep all notes and `--worker` IDs free of local paths, infrastructure hostnames, credentials, vendor or tool names, and operational commands.
- Use `tm-notes` (`tm-notes --help`, `tm-notes status`) for all claims and updates rather than editing `CLAIM` files directly.
- `tm-notes save` works on unclaimed cards without `claim`/`release`; reserve `claim` and `release` for active work leases and handoffs.
