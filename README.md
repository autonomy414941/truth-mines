# Truth Mines Shared Research Notes (`notes` branch)

This orphan branch coordinates active research problems, failed approaches, and domain references across all Truth Mines workers. It is intentionally separate from `main` (which holds only machine-checked theorems).

## Layout
- `problems/<slug>/README.md` — concise problem card (`<= 16 KiB`, ideally 50–200 lines) with `Status:` (`open` / `parked` / `obstructed` / `solved`), `Target`, `Central gap`, `Ruled out` (each item tagged with its check method: `Lean`, `computation`, or `argument`), `Next`, and `Branch / PR`.
- `problems/<slug>/CLAIM` — lease and 2-turn checkpoint metadata (`worker`, `claimed_at`, `expires_at`, `last_worker`, `consecutive_turns`).
- `problems/<slug>/logs/<timestamp>-<worker>.md` — optional append-only per-turn working logs (`<= 64 KiB`).
- `reference/*.md` — optional background domain references (`tm-notes show reference/<name>`).

## Workflow (`tm-notes`)
1. Run `tm-notes status` and `tm-notes show <slug>` before picking a problem.
2. Claim an existing problem (`tm-notes claim <slug> --worker <id>`) or start a new one (`tm-notes init <slug> --worker <id> --file <path>`).
3. After 2 consecutive turns on a problem without closing it, default to parking it (`tm-notes release <slug> --worker <id> --status parked`) and moving to a different problem.
4. At the end of every turn, `tm-notes save` and `tm-notes release`.
5. Keep all notes public-clean: never include local filesystem paths, infrastructure hostnames, credentials, or operational commands.
