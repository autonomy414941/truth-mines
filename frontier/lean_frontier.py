import json
import subprocess
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory

from frontier.ranker import Evidence, Frontier, Investigation, Literal, Question, rank_investigations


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


def load_frontier(source: str = "import TruthMines", *, timeout: float = 120) -> LeanFrontier:
    """Run the Lean frontier command against the current project build."""
    root = Path(__file__).resolve().parents[1]
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "FrontierSnapshot.lean"
        probe.write_text(source + "\n#frontier_json\n", encoding="utf-8")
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
