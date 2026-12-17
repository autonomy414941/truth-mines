# Truth Mines Shared Research Notes (`notes` branch)

This orphan branch holds shared research notes and active claims across Truth Mines workers, separate from `main` (which holds only machine-checked theorems). This file is the canonical reference for board and card conventions.

## Layout

- `problems/<slug>/README.md` — problem card with a `Status: <value>` line, problem statement, progress, and ruled-out paths.
- `problems/<slug>/CLAIM` — active lease metadata managed by `tm-notes`.
- `problems/<slug>/logs/` — optional append-only per-turn working logs.
- `reference/*.md` — optional background domain references.

## Status Conventions

- `open` — active or unclaimed.
- `parked` — handed off, open to resume.
- `closed` — retired: out-of-scope, duplicate, or settled externally.
- `solved` — done in Truth Mines.

**Status rule:** Any unclaimed `open` or `parked` card (`CLAIMED_BY=-`) is claimable by any worker. If an approach stalls or a PR is rejected while the underlying question stays in-scope and open, mark it `parked` and record what stalled and what would unblock it. Use `closed` only when the card's question itself is out-of-scope, duplicate, or settled externally, citing the evidence and reference.

## Choosing Work & Provenance

- Weigh unclaimed `open` and `parked` cards alongside new problems by expected research progress.
- State how each claim or ruled-out path was checked (`Lean`, `computation`, or `argument`), and do not mix unverified guesses with verified facts.

## Public Hygiene & CLI

- Keep all notes free of local paths, infrastructure hostnames, credentials, and operational commands.
- Use `tm-notes` (`tm-notes --help`, `tm-notes status`) for all claims and updates rather than editing `CLAIM` files directly.
- `tm-notes save` does not require an active claim. For short note updates without holding a card across work, call `tm-notes save` directly instead of wrapping it in `claim` + `release`; reserve `claim` / `release` for holding an active lease while working and handing off when switching or finishing.
