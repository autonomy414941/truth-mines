import json
import re
import subprocess
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory

from frontier.ranker import Evidence, Frontier, Investigation, Literal, Question, rank_investigations

_HEADER_IMPORT_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.]+)")


def _parse_truthmines_imports(text: str) -> set[str]:
    """Extract `TruthMines.*` imports from the Lean module header only."""
    imports: set[str] = set()
    block_depth = 0
    for line in text.splitlines():
        stripped = line.strip()
        if block_depth:
            block_depth = max(0, block_depth + stripped.count("/-") - stripped.count("-/"))
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped.startswith("/-"):
            block_depth = max(0, stripped.count("/-") - stripped.count("-/"))
            continue
        if stripped in {"module", "prelude"}:
            continue
        match = _HEADER_IMPORT_RE.match(stripped)
        if match:
            mod = match.group(1)
            if mod.startswith("TruthMines."):
                imports.add(mod)
            continue
        break
    return imports


@dataclass(frozen=True)
class LeanFrontier:
    claims: tuple[str, ...]
    evidence: tuple[Evidence, ...]
    search_keys: dict[str, tuple[str, ...]] = field(default_factory=dict)

    def rank(
        self, investigations: Iterable[Investigation], attempted: Iterable[str] = ()
    ) -> Frontier:
        investigations = tuple(investigations)
        mentioned = {
            literal.statement
            for investigation in investigations
            for literal in investigation.requires | {investigation.seeks}
        }
        if unknown := mentioned.difference(self.claims):
            raise ValueError(f"Unknown Lean claims: {', '.join(sorted(unknown))}")
        questions = []
        for claim in self.claims:
            literal = Literal(claim)
            questions.append(Question(claim, (frozenset({literal}),), literal.negated()))
        return rank_investigations(questions, investigations, self.evidence, attempted)


def _decode_snapshot(stdout: str) -> LeanFrontier:
    prefix = "truth-mines-frontier "
    snapshots = []
    for line in stdout.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(message, dict) or message.get("severity") != "information":
            continue
        data = message.get("data")
        if isinstance(data, str) and data.startswith(prefix):
            snapshots.append(json.loads(data.removeprefix(prefix)))
    if len(snapshots) != 1 or not isinstance(snapshots[0], list):
        raise ValueError("Expected one Lean frontier snapshot")

    claims = {}
    search_keys = {}
    for entry in snapshots[0]:
        if not isinstance(entry, dict):
            raise ValueError("Invalid Lean frontier entry")
        claim, proofs = entry.get("claim"), entry.get("proofs")
        if not isinstance(claim, str) or not claim.strip() or not isinstance(proofs, list):
            raise ValueError("Invalid Lean frontier entry")
        if claim in claims:
            raise ValueError(f"Duplicate Lean claim: {claim}")
        keys = entry.get("search_keys", [])
        if not isinstance(keys, list) or any(not isinstance(key, str) for key in keys):
            raise ValueError(f"Invalid Lean search keys for {claim}")
        search_keys[claim] = tuple(keys)

        records = set()
        for proof in proofs:
            if not isinstance(proof, dict) or not isinstance(proof.get("holds"), bool):
                raise ValueError(f"Invalid Lean theorem for {claim}")
            records.add(Evidence(Literal(claim, proof["holds"]), proof.get("theorem")))
        if len({record.literal for record in records}) > 1:
            raise ValueError(f"Conflicting evidence for {claim}")
        claims[claim] = sorted(records, key=lambda record: record.source)

    evidence = tuple(record for records in claims.values() for record in records)
    return LeanFrontier(tuple(claims), evidence, search_keys)


def _default_frontier_source(root: Path) -> str:
    """Build import statements covering every Lean module under TruthMines/."""
    tm_dir = root / "TruthMines"
    if not tm_dir.is_dir():
        return "import TruthMines.Frontier"
    imp_map: dict[str, set[str]] = {}
    for lean_file in sorted(tm_dir.rglob("*.lean")):
        rel_parts = lean_file.relative_to(root).with_suffix("").parts
        if any(not part or part.startswith(".") or " " in part for part in rel_parts):
            continue
        mod = ".".join(rel_parts)
        text = lean_file.read_text(encoding="utf-8", errors="replace")
        imp_map[mod] = _parse_truthmines_imports(text)
    imported_by_other: set[str] = set()
    for deps in imp_map.values():
        imported_by_other.update(deps)
    leaves = sorted(set(imp_map) - imported_by_other)
    ordered: list[str] = []
    if "TruthMines.Frontier" in imp_map:
        ordered.append("TruthMines.Frontier")
    for mod in leaves:
        if mod != "TruthMines.Frontier":
            ordered.append(mod)
    if not ordered:
        return "import TruthMines.Frontier"
    return "\n".join(f"import {mod}" for mod in ordered)


def load_frontier(source: str | None = None, *, timeout: float = 120) -> LeanFrontier:
    """Run the Lean frontier command against the current project build."""
    root = Path(__file__).resolve().parents[1]
    effective_source = _default_frontier_source(root) if source is None else source
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "FrontierSnapshot.lean"
        probe.write_text(effective_source + "\n#frontier_json\n", encoding="utf-8")
        try:
            result = subprocess.run(
                ["lake", "env", "lean", "--json", str(probe)],
                cwd=root,
                capture_output=True,
                encoding="utf-8",
                timeout=timeout,
            )
        except FileNotFoundError as error:
            raise RuntimeError("Lake is required to load the Lean frontier") from error
        except subprocess.TimeoutExpired as error:
            raise RuntimeError("Lean timed out while loading the frontier") from error
    if result.returncode:
        diagnostics = "\n".join(output.strip() for output in (result.stdout, result.stderr) if output.strip())
        raise RuntimeError(f"Lean could not load the frontier\n{diagnostics}")
    return _decode_snapshot(result.stdout)
